module

public import classify.Effective
public import classify.Fast
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
namespace PiFractions
open Polynomial Real

def rowFraction (a b : ℕ) : ℚ :=
  let s := PiIntegral.row a (2*b);
  -4 * (s.r : ℚ) / ((a+2*b).factorial : ℚ) / (s.u : ℚ)

theorem fraction_eq_row {A b : ℕ} {S : ℤ[X]} {c : ℤ}
    (eq : X^A*(1-X)^(2*b) = (1+X^2)*S + C c) :
    fraction (A+2*b) S.coeff c = rowFraction A b := by
  by_cases hn : 0 < A+2*b
  · obtain ⟨hu, hr, _⟩ := PiIntegral.row_correct A (2*b)
    have hi := evaluate_all (R:=ℂ) hn S c eq Complex.I
    rw [Complex.I_sq, add_neg_cancel, zero_mul, zero_add] at hi
    have h := hu.trans hi
    have he := congrArg Complex.re h
    have hv := congrArg Complex.im h
    simp at he hv
    have hu' : (PiIntegral.row A (2*b)).u = c := by exact_mod_cast he
    have hv' : (PiIntegral.row A (2*b)).v = 0 := by exact_mod_cast hv
    have hz : PiIntegral.J 0 0 = π/4 := by
      simp [PiIntegral.J, kernel, Real.arctan_one]
    rw [hu', hv', Int.cast_zero, zero_mul, sub_zero, hz] at hr
    unfold PiIntegral.J at hr
    have hp : DividesOut A b S.coeff c := evaluate_all hn S c eq
    rw [quotient_integral hp, add_sub_cancel_right] at hr
    apply Rat.cast_injective (α:=ℝ)
    unfold fraction rowFraction
    dsimp only
    rw [hu']
    push_cast
    rw [hr]
    have hf : ((A+2*b).factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [← mul_assoc, mul_right_comm (-4:ℝ), mul_div_cancel_right₀ _ hf]
  · have ha : A = 0 := by omega
    have hb : b = 0 := by omega
    subst A b
    simp [fraction, rowFraction, PiIntegral.row, PiIntegral.axis]

abbrev InitialList (A b : ℕ) (r : ℚ) : Prop :=
  (A=1 ∧ b=1 ∧ r=3) ∨ (A=2 ∧ b=0 ∧ r=4) ∨
  (A=3 ∧ b=1 ∧ r=19/6) ∨ (A=4 ∧ b=2 ∧ r=22/7)

abbrev below (r z : ℚ) : Prop :=
  (r.den:ℚ)^2*(3141593/1000000 - r) < z ∧ (r.den:ℚ)^2*(r-3141592/1000000) < z

abbrev above (r z : ℚ) : Prop :=
  z < (r.den:ℚ)^2*(3141592/1000000 - r) ∨ z < (r.den:ℚ)^2*(r-3141593/1000000)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem initial_checks : ∀ A : Fin 12, ∀ b : Fin 6,
    A.val+2*b.val < 12 → A.val%2 = b.val%2 →
    let r := rowFraction A.val b.val
    (if InitialList A.val b.val r then below r 1 else above r 1) ∧
    (if A.val = 4 ∧ b.val = 2 then below r (1/10) else above r (1/10)) := by
  decide +kernel

end PiFractions
