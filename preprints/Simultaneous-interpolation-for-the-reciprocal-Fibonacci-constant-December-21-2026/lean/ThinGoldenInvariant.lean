module

public import ThinGoldenSamples
public import ThinErrorRate

@[expose] public section

open Polynomial
open scoped goldenRatio

namespace Thin

/-- Golden-field invariant exclusion starting at a fixed tail of the
sample progression. The raw error bound is per component and per place.
The transfer bound uses the product over the two places. -/
theorem golden_shifted_det_ne_zero
    (n₀ : ℕ) (t₀₀ t₀₁ t₁₀ t₁₁ : GoldenField[X])
    (ξ : ℝ) (hξ₀ : ξ ∉ Set.range goldenEmbPlus) (hξ₁ : ξ ∉ Set.range goldenEmbMinus)
    (h : ℕ → GoldenField) (Q P : ℕ → GoldenField × GoldenField)
    (hh : ∀ n, h n ≠ 0) (hFrame : ∀ n, rowDet (Q n) (P n) ≠ 0)
    (hQ : ∀ n, transferColumn t₀₀ t₀₁ t₁₀ t₁₁ (goldenX (n₀ + n)) (Q n) =
      rowScale (h n) (Q (n + 1)))
    (hP : ∀ n, transferColumn t₀₀ t₀₁ t₁₀ t₁₁ (goldenX (n₀ + n)) (P n) =
      rowScale (h n) (P (n + 1)))
    (H H₀ B C C₀ : ℝ) (hgap : H < 2 * B)
    (hlog : ∀ n, Real.log (|goldenEmbPlus (h n)| * |goldenEmbMinus (h n)|) ≤ H * n + H₀)
    (hraw : ∀ n (σ : GoldenField →+* ℝ), σ = goldenEmbPlus ∨ σ = goldenEmbMinus →
      |σ (Q n).1 * ξ - σ (P n).1| ≤ Real.exp (-(B/2) * (n : ℝ)^2 + C * n + C₀) ∧
      |σ (Q n).2 * ξ - σ (P n).2| ≤ Real.exp (-(B/2) * (n : ℝ)^2 + C * n + C₀))
    {A : GoldenField[X] × GoldenField[X]} (hA : A ≠ 0) :
    rowDet A (transferRow (-goldenAlpha^2) t₀₀ t₀₁ t₁₀ t₁₁ A) ≠ 0 := by
  let x : ℕ → GoldenField := fun n => goldenX (n₀ + n)
  refine shifted_det_ne_zero (-goldenAlpha^2)
    (neg_ne_zero.mpr (pow_ne_zero _ goldenAlpha_ne_zero))
    t₀₀ t₀₁ t₁₀ t₁₁ goldenEmbPlus goldenEmbMinus ξ hξ₀ hξ₁
    x h Q P ?_ hh hFrame hQ hP ?_ H H₀ B hgap hlog ?_ hA
  · intro n
    simp only [x, ← Nat.add_assoc, goldenX_succ]
  · intro f
    obtain ⟨D, hD, hpoly⟩ := golden_norm_eval_denominator f
    exact ⟨D, hD, fun n => hpoly (n₀ + n)⟩
  · intro R hR
    have hne (σ : GoldenField →+* ℝ) (hξ : ξ ∉ Set.range σ) (n : ℕ) :
        frameError σ ξ (x n) R (Q n) (P n) ≠ 0 :=
      embedded_error_ne_zero σ hξ (frame_contractions_ne_zero
        (eval_primitive_row (x n) hR) (hFrame n))
    have ha : 0 ≤ 2 * Real.log φ := by have := Real.log_pos Real.one_lt_goldenRatio; positivity
    refine frameError_log_rate goldenEmbPlus goldenEmbMinus ξ R x Q P
      (2 * Real.log φ) (2 * Real.log φ * n₀) B C C₀ ha (by positivity) ?_ ?_ hraw
        (hne goldenEmbPlus hξ₀) (hne goldenEmbMinus hξ₁)
    · intro n
      simpa only [x, Nat.cast_add, mul_add, add_comm] using goldenX_embPlus_abs_le (n₀ + n)
    · intro n
      simpa only [x, Nat.cast_add, mul_add, add_comm] using goldenX_embMinus_abs_le (n₀ + n)

end Thin
