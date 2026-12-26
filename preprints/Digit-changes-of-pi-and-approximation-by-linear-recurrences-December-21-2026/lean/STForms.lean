import STPoint
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.Subfield.Basic

/-! Archimedean forms. The lower-left block both selects the shared coordinate
and subtracts the linear combination representing multiplication by z. -/

noncomputable section

namespace BinaryRank.Shift

variable {A B : Type} [DecidableEq A] [DecidableEq B]

def forms (x : ℝ) (f : A → B) (R : A → B → ℚ) : Matrix (B ⊕ A) (B ⊕ A) ℂ :=
  Matrix.fromBlocks 1 0
    (Matrix.of fun i j => (if f i = j then (x:ℂ) else 0) - (R i j : ℂ)) (-1)

theorem entries {F : Subfield ℂ} {x : ℝ} (hx : (x:ℂ) ∈ F) (f : A → B) (R : A → B → ℚ) :
    ∀ i j, forms x f R i j ∈ F := by
  rintro (i|i) (j|j)
  · simp only [forms, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    split <;> simp
  · exact zero_mem F
  · simp only [forms, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    exact sub_mem (by split <;> simp [hx]) (SubfieldClass.ratCast_mem F _)
  · simp only [forms, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply]
    split <;> simp

variable [Fintype A] [Fintype B]

theorem independent (x : ℝ) (f : A → B) (R : A → B → ℚ) :
    LinearIndependent ℂ (forms x f R).row := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A := forms x f R)
  simp [forms, Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg]

theorem left_norm (x : ℝ) (f : A → B) (R : A → B → ℚ)
    (q : ℕ) (p : ℤ) (n : ℕ) (u : B → ℕ) (j : B) :
    ‖(forms x f R).mulVec (fun d => (point f q p n u d : ℂ)) (.inl j)‖ =
      (q:ℝ) * 2^n * 2^(u j) := by
  simp only [forms, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
    add_zero, Sum.elim_inl, Function.comp_apply, point, Complex.norm_intCast]
  push_cast
  exact abs_of_nonneg (by positivity)

theorem right_norm (x : ℝ) (f : A → B) (R : A → B → ℚ)
    (q : ℕ) (p : ℤ) (n : ℕ) (u : B → ℕ) (z : ℝ) (i : A)
    (hR : ∑ j, (R i j : ℝ) * 2^(u j) = z * 2^(u (f i))) :
    ‖(forms x f R).mulVec (fun d => (point f q p n u d : ℂ)) (.inr i)‖ =
      |(q:ℝ) * 2^n * (x - z) - p| * 2^(u (f i)) := by
  have hr := congrArg Complex.ofReal hR
  push_cast at hr
  have he : (forms x f R).mulVec (fun d => (point f q p n u d : ℂ)) (.inr i) =
      Complex.ofReal (((q:ℝ) * 2^n * (x - z) - p) * 2^(u (f i))) := by
    simp only [forms, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
    simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Function.comp_apply, point, Sum.elim_inl]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have he' : (∑ j, (R i j : ℂ) * ((q:ℂ) * 2^n * 2^(u j))) =
        ((q:ℂ) * 2^n) * ((z:ℂ) * 2^(u (f i))) := by
      rw [← hr, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he']
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ 2^(u (f i)) by positivity)]

end BinaryRank.Shift
