module

public import ThinGolden

@[expose] public section

open Polynomial
open scoped goldenRatio

namespace Thin

@[simp] theorem goldenEmbPlus_X (n : ℕ) : goldenEmbPlus (goldenX n) = (-φ^2)^n := by
  simp [goldenX]

@[simp] theorem goldenEmbMinus_X (n : ℕ) : goldenEmbMinus (goldenX n) = (-ψ^2)^n := by
  simp [goldenX]

theorem goldenX_pair_product (n : ℕ) :
    goldenEmbPlus (goldenX n) * goldenEmbMinus (goldenX n) = 1 := by
  rw [goldenEmbPlus_X, goldenEmbMinus_X, ← mul_pow]
  rw [show (-φ ^ 2) * (-ψ ^ 2) = (φ * ψ)^2 by ring, Real.goldenRatio_mul_goldenConj]
  norm_num

theorem goldenX_pair_norm_adjustment (n d : ℕ) (z : GoldenField) :
    |goldenEmbPlus (goldenX n ^ d * z)| * |goldenEmbMinus (goldenX n ^ d * z)| =
      |goldenEmbPlus z| * |goldenEmbMinus z| := by
  rw [← abs_mul, ← abs_mul]
  simp only [map_mul, map_pow]
  congr 1
  calc
    _ = (goldenEmbPlus (goldenX n) * goldenEmbMinus (goldenX n))^d *
        (goldenEmbPlus z * goldenEmbMinus z) := by rw [mul_pow]; ring
    _ = _ := by rw [goldenX_pair_product, one_pow, one_mul]

theorem goldenX_nonzero (n : ℕ) : goldenX n ≠ 0 :=
  pow_ne_zero n (neg_ne_zero.mpr (pow_ne_zero 2 goldenAlpha_ne_zero))

theorem goldenX_embPlus_abs_le (n : ℕ) :
    |goldenEmbPlus (goldenX n)| ≤ Real.exp ((2 * Real.log φ) * n) := by
  rw [goldenEmbPlus_X, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg φ)]
  apply le_of_eq
  have hφ : 0 < φ := Real.goldenRatio_pos
  rw [show 2 * Real.log φ * (n : ℝ) = (n : ℝ) * (2 * Real.log φ) by ring,
    Real.exp_natCast_mul, show (2 : ℝ) * Real.log φ = (2 : ℕ) * Real.log φ by norm_num,
    Real.exp_natCast_mul, Real.exp_log hφ]

theorem goldenX_embMinus_abs_le (n : ℕ) :
    |goldenEmbMinus (goldenX n)| ≤ Real.exp ((2 * Real.log φ) * n) := by
  rw [goldenEmbMinus_X, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg ψ)]
  have hψ : |ψ| ≤ 1 := abs_le.mpr ⟨Real.neg_one_lt_goldenConj.le, Real.goldenConj_neg.le.trans zero_le_one⟩
  have hψsq : ψ^2 ≤ 1 := (sq_abs ψ).symm.trans_le (by nlinarith [abs_nonneg ψ])
  have h1 : (ψ^2)^n ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (sq_nonneg ψ) hψsq n
  apply h1.trans
  exact Real.one_le_exp (by have := Real.log_pos Real.one_lt_goldenRatio; positivity)

end Thin
