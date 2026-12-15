module

public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-! # A monic multiple with a short, divisible remainder -/

namespace Expo.Degree
open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Choose one quotient by `u` for each entry, keeping repeated factors. -/
private theorem unscaled_product (ys : List R) {u : R} (hu : ∀ y ∈ ys, u ∣ y) :
    ∃ P : R[X], P.Monic ∧ P.degree = ys.length ∧
      P.scaleRoots u = (ys.map (fun y => X - C y)).prod := by
  induction ys with
  | nil => exact ⟨1, monic_one, by simp, by simp⟩
  | cons y ys ih =>
    obtain ⟨x, hx⟩ := hu y List.mem_cons_self
    obtain ⟨P, hP, hd, hs⟩ := ih (fun t ht => hu t (List.mem_cons_of_mem y ht))
    refine ⟨(X - C x) * P, (monic_X_sub_C x).mul hP, ?_, ?_⟩
    · rw [degree_mul, degree_X_sub_C, hd, List.length_cons, Nat.cast_add,
        Nat.cast_one, add_comm]
    · rw [mul_scaleRoots_of_noZeroDivisors, X_sub_C_scaleRoots, hs, List.map_cons,
        List.prod_cons, hx, mul_comm x u]

/-- Subtract the remainder modulo the monic product before scaling its roots.
The coefficients below degree `D` vanish from the list length onward and
gain one factor of `u` per degree below `D`. -/
theorem small_remainder (ys : List R) {u : R} (hu : ∀ y ∈ ys, u ∣ y)
    {D : ℕ} (hD : ys.length ≤ D) :
    ∃ F : R[X], F.Monic ∧ F.natDegree = D ∧
      (ys.map (fun y => X - C y)).prod ∣ F ∧
      ∀ j < D, u ^ (D-j) ∣ F.coeff j ∧ (ys.length ≤ j → F.coeff j = 0) := by
  obtain ⟨P, hP, hd, hs⟩ := unscaled_product ys hu
  let A : R[X] := X ^ D
  let B := A %ₘ P
  have hB : B.degree < ys.length := (degree_modByMonic_lt A hP).trans_eq hd
  have hA : A.degree = D := degree_X_pow D
  have hlt : B.degree < A.degree := by
    rw [hA]
    exact hB.trans_le (Nat.cast_le.mpr hD)
  have hdeg : (A - B).natDegree = D :=
    natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt hlt).trans hA)
  have hdiv : P ∣ A - B := dvd_sub_comm.mp (dvd_modByMonic_sub A P)
  refine ⟨(A - B).scaleRoots u, (monic_scaleRoots_iff u).mpr
      ((monic_X_pow D).sub_of_left hlt), (natDegree_scaleRoots _ _).trans hdeg,
      ?_, ?_⟩
  · rw [← hs]
    exact scaleRoots_dvd _ _ hdiv
  · intro j hj
    rw [coeff_scaleRoots, hdeg]
    refine ⟨dvd_mul_left _ _, fun hlen => ?_⟩
    have hb : B.coeff j = 0 :=
      coeff_eq_zero_of_degree_lt (hB.trans_le (Nat.cast_le.mpr hlen))
    simp [A, coeff_sub, hb, coeff_X_pow, hj.ne]

end Expo.Degree
