module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Taylor expansions at x with increment g(x) T. The normalization of g
allows us to divide without introducing a fraction field or assuming g(0) ≠ 0. -/
namespace Multiplicity
noncomputable section
open Polynomial
variable {K : Type*} [Field K]

def jet (g f : K[X]) : PowerSeries K[X] :=
  PowerSeries.mk fun i => g ^ i * hasseDeriv i f

def unitJet (g : K[X]) : PowerSeries K[X] :=
  PowerSeries.mk fun i => if i = 0 then 1 else g ^ (i - 1) * hasseDeriv i g

theorem jet_coeff (g f : K[X]) (i : ℕ) :
    PowerSeries.coeff i (jet g f) = g ^ i * hasseDeriv i f := PowerSeries.coeff_mk _ _

theorem unitJet_zero (g : K[X]) : PowerSeries.coeff 0 (unitJet g) = 1 := by
  simp [unitJet]

theorem jet_self (g : K[X]) : jet g g = PowerSeries.C g * unitJet g := by
  ext i : 1
  rw [jet_coeff, PowerSeries.coeff_C_mul]
  cases i with
  | zero => simp [unitJet_zero]
  | succ i => simp [unitJet, pow_succ']; ring

theorem jet_mul (g f h : K[X]) : jet g (f*h) = jet g f * jet g h := by
  ext i : 1
  rw [jet_coeff, hasseDeriv_mul, Finset.mul_sum, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [jet_coeff, jet_coeff, ← Finset.mem_antidiagonal.mp hx, pow_add]
  ring

theorem jet_sub (g f h : K[X]) : jet g (f-h) = jet g f - jet g h := by
  ext i : 1
  simp [jet_coeff, mul_sub]

theorem jet_deriv (g f : K[X]) :
    PowerSeries.derivative (jet g f) = PowerSeries.C g * jet g (derivative f) := by
  ext i : 1
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, jet_coeff, jet_coeff]
  have e := DFunLike.congr_fun (hasseDeriv_comp (R := K) i 1) f
  change hasseDeriv i (hasseDeriv 1 f) = (i+1).choose i • hasseDeriv (i+1) f at e
  simp only [hasseDeriv_one',
    Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at e
  rw [e, pow_succ]
  ring

def quotientJet (g h : K[X]) :=
  jet g h * PowerSeries.invOfUnit (unitJet g) 1

theorem jet_factor (g h : K[X]) : jet g h = unitJet g * quotientJet g h := by
  have h0 : PowerSeries.constantCoeff (unitJet g) = (↑(1 : K[X]ˣ) : K[X]) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, unitJet_zero]; rfl
  unfold quotientJet
  rw [mul_left_comm, PowerSeries.mul_invOfUnit _ _ h0, mul_one]

def pairW (g h : K[X]) := g * derivative h - h * derivative g

private theorem ps_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries.derivative (f * g) =
      f * PowerSeries.derivative g + g * PowerSeries.derivative f := by
  rw [Derivation.leibniz]; rfl

theorem quotient_deriv {g : K[X]} (hg : g ≠ 0) (h : K[X]) :
    jet g (pairW g h) = unitJet g ^ 2 * PowerSeries.derivative (quotientJet g h) := by
  have hc : PowerSeries.C g ≠ 0 := by
    intro e
    exact hg (by simpa using congrArg (PowerSeries.coeff 0) e)
  apply mul_left_cancel₀ hc
  have e : PowerSeries.C g * jet g (pairW g h) =
      jet g g * PowerSeries.derivative (jet g h) -
      jet g h * PowerSeries.derivative (jet g g) := by
    rw [pairW, jet_sub, jet_mul, jet_mul, jet_deriv, jet_deriv]; ring
  rw [e, jet_self, jet_factor g h, ps_mul, ps_mul]
  simp only [PowerSeries.derivative_C, mul_zero, add_zero]
  ring

end
end Multiplicity
