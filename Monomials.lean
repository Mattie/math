module

public import PolyWr
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer

@[expose] public section

namespace Multiplicity
open Polynomial
noncomputable section

variable {p n : ℕ} [Fact p.Prime]

def vand (K : Type*) [Field K] (e : Fin n → ℕ) : K :=
  (Matrix.vandermonde (fun i => (e i : K))).det

theorem vand_ne (K : Type*) [Field K] [CharZero K] {e : Fin n → ℕ}
    (he : Function.Injective e) : vand K e ≠ 0 := by
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (fun _ _ h => he (Nat.cast_injective h))

theorem falling_det (K : Type*) [Field K] (e : Fin n → ℕ) :
    Matrix.det (Matrix.of fun (i j : Fin n) => ((e j).descFactorial i.val : K)) = vand K e := by
  rw [vand, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _
    (fun i : Fin n => descPochhammer K i.val) (fun i => descPochhammer_natDegree _ _)
    (fun i => monic_descPochhammer _ _), ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [descPochhammer_eval_eq_descFactorial]

theorem scaled_deriv (K : Type*) [Field K] (a i : ℕ) :
    (X : K[X])^i * derivative^[i] (X^a) = X^a * C (a.descFactorial i : K) := by
  rw [iterate_derivative_X_pow_eq_C_mul]
  rcases le_or_gt i a with hi | hi
  · rw [mul_comm (C _), ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi]

theorem initial_monomials (e : Fin n → ℕ) :
    X^tri n * initial (fun j => (X : (PadicComplex p)[X]) ^ e j) =
      X^(∑ j, e j) * C (vand (PadicComplex p) e) := by
  let V := Matrix.of fun (i j : Fin n) => ((e j).descFactorial i.val : PadicComplex p)
  let A := Matrix.of fun (i j : Fin n) =>
    derivative^[i.val] ((X : (PadicComplex p)[X]) ^ e j)
  rw [ordinary_init, tri, ← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_column _ A,
      ← falling_det, RingHom.map_det, ← Finset.prod_pow_eq_pow_sum, ← Matrix.det_mul_row _ (C.mapMatrix V)]
  congr 1
  ext i j : 1
  exact scaled_deriv _ _ _

theorem vand_cons (K : Type*) [Field K] (e : Fin n → ℕ) (t : ℕ) :
    vand K (Fin.cons t e) = (∏ i, ((e i : K) - t)) * vand K e := by
  have e1 {m : ℕ} (i : Fin m) (f : Fin m → K) :
      (∏ j ∈ Finset.Ioi i, f j) = ∏ j, if i < j then f j else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  simp only [vand, Matrix.det_vandermonde, e1]
  rw [Fin.prod_univ_succ]
  simp [Fin.prod_univ_succ]
theorem wr_monomials (e : Fin n → ℕ) :
    (PowerSeries.X : PowerSeries (PadicComplex p))^tri n *
      wr (fun j => PowerSeries.X ^ e j) =
      PowerSeries.X^(∑ j, e j) * PowerSeries.C (vand (PadicComplex p) e) := by
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := PadicComplex p)) (initial_monomials (p := p) e)
  simpa only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_C, initial_wr] using h

#print axioms wr_monomials
end
end Multiplicity
