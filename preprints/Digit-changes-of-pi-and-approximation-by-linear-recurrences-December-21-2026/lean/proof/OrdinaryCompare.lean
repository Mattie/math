import OrdinaryPacking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace PiClose
open Real Filter
open scoped Topology

theorem ordinary_exists_rational_log {g δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℚ, 0 < (ρ : ℝ) ∧ g - δ ≤ log (ρ : ℝ) ∧ log (ρ : ℝ) ≤ g := by
  obtain ⟨ρ, hlo, hhi⟩ := exists_rat_btwn (Real.exp_lt_exp.mpr (show g - δ < g by linarith))
  have hp := (Real.exp_pos _).trans hlo
  refine ⟨ρ, hp, ?_, ?_⟩
  · simpa using Real.log_le_log (Real.exp_pos _) hlo.le
  · simpa using Real.log_le_log hp hhi.le

private theorem ordinary_cosh_lower {y : ℝ} (hy : 0 ≤ y) :
    1 + y^2 / 2 ≤ cosh y := by
  have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ y / 2 by positivity)
  have hsq := pow_le_pow_left₀ (show 0 ≤ y / 2 by positivity) hs 2
  have h := Real.cosh_two_mul (y / 2)
  rw [show 2 * (y / 2) = y by ring, Real.cosh_sq'] at h
  nlinarith

noncomputable def ordinaryK (m t : ℝ) : ℕ :=
  ⌊exp (m * t / 2 + log (m * log m) / 4)⌋₊

noncomputable def ordinaryA (m t : ℝ) : ℝ :=
  (1 + exp t) * ((ordinaryK m t : ℝ) ^ (-1 / m))

/-- The floor preserves the coefficient 1/4 of the quadratic gain. -/
theorem ordinary_A_floor_lower {m t : ℝ} (hm : 1 < m) (ht : 0 ≤ t)
    (hK : 0 < ordinaryK m t)
    (hL : log (m * log m) / (4 * m) ≤ 1) :
    (2 + t^2 / 4) * (1 - log (m * log m) / (4 * m)) ≤ ordinaryA m t := by
  have hm₀ : 0 < m := zero_lt_one.trans hm
  have hK₀ : (0 : ℝ) < ordinaryK m t := by exact_mod_cast hK
  have hK_le : (ordinaryK m t : ℝ) ≤ exp (m * t / 2 + log (m * log m) / 4) :=
    Nat.floor_le (Real.exp_pos _).le
  have hp := Real.rpow_le_rpow_of_nonpos hK₀ hK_le (show (-1 : ℝ) / m ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) hm₀.le)
  rw [← Real.exp_mul] at hp
  have he : (m * t / 2 + log (m * log m) / 4) * (-1 / m) =
      -(t / 2) + -(log (m * log m) / (4 * m)) := by field_simp; ring
  rw [he, Real.exp_add] at hp
  have hident : (1 + exp t) * exp (-(t / 2)) = 2 * cosh (t / 2) := by
    rw [Real.cosh_eq, add_mul, one_mul, ← Real.exp_add,
      show t + -(t / 2) = t / 2 by ring]
    ring
  have hcosh := ordinary_cosh_lower (show 0 ≤ t / 2 by positivity)
  calc
    _ ≤ (2 * cosh (t / 2)) * (1 - log (m * log m) / (4 * m)) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hL)
      nlinarith
    _ ≤ (2 * cosh (t / 2)) * exp (-(log (m * log m) / (4 * m))) :=
      mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (by positivity)
    _ ≤ ordinaryA m t := by
      rw [← hident, mul_assoc]
      exact mul_le_mul_of_nonneg_left hp (by positivity)

end PiClose
