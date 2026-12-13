module

public import LambertGap.RealKernel
public import LambertGap.OriginBorderShape
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-! A rectangular factorization of the real truncated bordered kernel. -/
namespace LambertGap

open Matrix
open scoped BigOperators Matrix

noncomputable section

/-- Evaluate the given powers at the successive strictly positive geometric nodes. -/
def geometricEvaluation {r N : ℕ} (q : ℝ) (s : Fin r → ℕ) : Matrix (Fin r) (Fin N) ℝ :=
  Matrix.of fun i j => q^(s i * (j.val+1))

/-- Select the first columns of the identity matrix. -/
def borderSelector {m N : ℕ} (hm : m ≤ N) : Matrix (Fin N) (Fin m) ℝ :=
  Matrix.of fun i j => if i = Fin.castLE hm j then 1 else 0

/-- The interaction between the two geometric index axes. -/
def geometricInteraction (q : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j i => q^((i.val+1)*(j.val+1))

theorem geometricEvaluation_mul_selector {r m N : ℕ} (q : ℝ) (s : Fin r → ℕ)
    (hm : m ≤ N) :
    (geometricEvaluation q s : Matrix (Fin r) (Fin N) ℝ) * borderSelector hm =
      geometricEvaluation q s := by
  ext i j
  simp [Matrix.mul_apply, geometricEvaluation, borderSelector, mul_ite]

theorem selector_transpose_mul_geometricEvaluation {r m N : ℕ} (q : ℝ) (s : Fin r → ℕ)
    (hm : m ≤ N) :
    (borderSelector hm)ᵀ * (geometricEvaluation q s)ᵀ = (geometricEvaluation q s)ᵀ := by
  rw [← Matrix.transpose_mul, geometricEvaluation_mul_selector]

theorem geometricEvaluation_mul_interaction_mul_transpose {r s N : ℕ} (q : ℝ)
    (rows : Fin r → ℕ) (cols : Fin s → ℕ) :
    geometricEvaluation q rows * geometricInteraction q N * (geometricEvaluation q cols)ᵀ =
      Matrix.of fun i j => truncatedCore q (rows i) (cols j) N := by
  ext a b
  simp only [Matrix.mul_apply, geometricEvaluation, geometricInteraction, Matrix.transpose_apply,
    Matrix.of_apply, Finset.sum_mul, ← pow_add, truncatedCore]
  let f := fun i j : ℕ => q^(rows a*(j+1)+(i+1)*(j+1)+cols b*(i+1))
  change (∑ i : Fin N, ∑ j : Fin N, f i.val j.val) = _
  have he (i : ℕ) : (∑ j : Fin N, f i j.val) = ∑ j ∈ Finset.range N, f i j :=
    Fin.sum_univ_eq_sum_range (f i) N
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range N, f i j),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  congr 1
  omega

@[simp] private theorem signedLabels_refl_inl {m n : ℕ} (s : Fin n → ℕ) (i : Fin m) :
    Origin.signedLabels (Equiv.refl _) s (.inl i) = -((i.val+1 : ℕ) : ℤ) := rfl

@[simp] private theorem signedLabels_refl_inr {m n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    Origin.signedLabels (Equiv.refl (Fin m ⊕ Fin n)) s (.inr i) = (s i : ℤ) := rfl

/-- The bordered truncation factors through the geometric powers on both
axes. Identity blocks carry the two sets of forced border indices. -/
theorem truncatedBorderedMatrix_factor {mR mC r s N : ℕ} (p : ℝ)
    (rows : Fin r → ℕ) (cols : Fin s → ℕ) (hr : mR ≤ N) (hc : mC ≤ N) :
    (Matrix.of fun (i : Fin mR ⊕ Fin r) (j : Fin mC ⊕ Fin s) =>
      truncatedBorderedEntry p
        (Origin.signedLabels (Equiv.refl _) rows i)
        (Origin.signedLabels (Equiv.refl _) cols j) N) =
      Matrix.fromBlocks (1 : Matrix (Fin mR) (Fin mR) ℝ) 0 0
        (geometricEvaluation p⁻¹ rows : Matrix (Fin r) (Fin N) ℝ) *
      Matrix.fromBlocks 0 (borderSelector hr)ᵀ (borderSelector hc) (geometricInteraction p⁻¹ N) *
      Matrix.fromBlocks (1 : Matrix (Fin mC) (Fin mC) ℝ) 0 0
        (geometricEvaluation p⁻¹ cols : Matrix (Fin s) (Fin N) ℝ)ᵀ := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    geometricEvaluation_mul_selector, selector_transpose_mul_geometricEvaluation,
    geometricEvaluation_mul_interaction_mul_transpose]
  apply Matrix.ext
  intro i j
  cases i with
  | inl i =>
    have hi : -((i.val+1 : ℕ) : ℤ) < 0 := by omega
    cases j with
    | inl j =>
      have hj : -((j.val+1 : ℕ) : ℤ) < 0 := by omega
      simp only [Matrix.of_apply, signedLabels_refl_inl, truncatedBorderedEntry,
        not_le.mpr hi, false_and, ite_false, borderedEntry, hi, hj, ite_true,
        Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
    | inr j =>
      have hj : ¬(cols j : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg _)
      simp only [Matrix.of_apply, signedLabels_refl_inl, signedLabels_refl_inr,
        truncatedBorderedEntry, not_le.mpr hi, false_and, ite_false, borderedEntry,
        hi, hj, ite_true, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, geometricEvaluation]
      rw [neg_mul, ← Nat.cast_mul, zpow_neg, zpow_natCast, inv_pow, Nat.mul_comm]
  | inr i =>
    cases j with
    | inl j =>
      have hj : -((j.val+1 : ℕ) : ℤ) < 0 := by omega
      have hi : ¬(rows i : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg _)
      simp only [Matrix.of_apply, signedLabels_refl_inl, signedLabels_refl_inr,
        truncatedBorderedEntry, not_le.mpr hj, and_false, ite_false, borderedEntry,
        hi, hj, ite_true, Matrix.fromBlocks_apply₂₁, geometricEvaluation]
      rw [mul_neg, ← Nat.cast_mul, zpow_neg, zpow_natCast, inv_pow]
    | inr j => simp [truncatedBorderedEntry]

end

end LambertGap
