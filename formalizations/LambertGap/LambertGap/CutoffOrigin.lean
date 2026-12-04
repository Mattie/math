import LambertGap.Cutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

namespace LambertGap.Cutoff
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

private theorem quadratic_integral (a b c lo hi : ℝ) :
    (∫ x in lo..hi, a * x ^ 2 + b * x + c) =
    a * ((hi ^ 3 - lo ^ 3) / 3) + b * ((hi ^ 2 - lo ^ 2) / 2) + c * (hi - lo) := by
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun x : ℝ => a * x ^ 2 + b * x)).intervalIntegrable lo hi)
    (continuous_const.intervalIntegrable lo hi)]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun x : ℝ => a * x ^ 2)).intervalIntegrable lo hi)
    ((by fun_prop : Continuous (fun x : ℝ => b * x)).intervalIntegrable lo hi)]
  rw [intervalIntegral.integral_const_mul a, intervalIntegral.integral_const_mul b]
  simp only [integral_pow, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem cost_first {x : ℝ} (hlo : 0 ≤ x) (hhi : x ≤ 1 / 1000) :
    originCost x (1 - x) = (5 / 2 : ℝ) * x ^ 2 + (-254 / 125) * x + 32249 / 62500 := by
  unfold originCost activePaths gap split
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem cost_middle_one {x : ℝ} (hlo : 1 / 1000 ≤ x) (hhi : x ≤ 41 / 125) :
    originCost (x + gap) (1 - x) = (5 / 2 : ℝ) * x ^ 2 + (-248 / 125) * x + 31249 / 62500 := by
  unfold originCost activePaths gap split
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem cost_middle_two {x : ℝ} (hlo : 41 / 125 ≤ x) (hhi : x ≤ 491 / 500) :
    originCost (x + gap) (1 - x) = (1 / 4 : ℝ) * x ^ 2 + (-127 / 250) * x + 806 / 3125 := by
  unfold originCost activePaths gap split
  simp only [min_def, max_def]
  split_ifs <;> (try linarith) <;> ring_nf <;> nlinarith

private theorem cost_middle_three {x : ℝ} (hlo : 491 / 500 ≤ x) (hhi : x ≤ 499 / 500) :
    originCost (x + gap) (1 - x) = (1 / 2 : ℝ) * x ^ 2 + (-999 / 1000) * x + 499001 / 1000000 := by
  unfold originCost activePaths gap split
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem cost_middle_four {x : ℝ} (hlo : 499 / 500 ≤ x) (hhi : x ≤ 1) :
    originCost (x + gap) (1 - x) = (1 / 4 : ℝ) * x ^ 2 + (-1 / 2) * x + 1 / 4 := by
  unfold originCost activePaths gap split
  simp only [min_def, max_def]
  split_ifs <;> (try linarith) <;> ring_nf <;> nlinarith

private theorem cost_gap {x : ℝ} (hlo : 1 / 1000 ≤ x) (hhi : x ≤ 17 / 1000) :
    originCost x (1 - split) = 1 * x ^ 2 + (-203 / 200) * x + 1029937 / 2000000 := by
  unfold originCost activePaths gap split
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem integral_of_quadratic (f : ℝ → ℝ) (a b c lo hi : ℝ)
    (hle : lo ≤ hi)
    (h : ∀ x ∈ Set.Icc lo hi, f x = a * x ^ 2 + b * x + c) :
    (∫ x in lo..hi, f x) =
    a * ((hi ^ 3 - lo ^ 3) / 3) + b * ((hi ^ 2 - lo ^ 2) / 2) + c * (hi - lo) := by
  rw [← quadratic_integral]
  apply intervalIntegral.integral_congr
  intro x hx
  exact h x (by simpa only [Set.uIcc_of_le hle] using hx)

theorem originConstant_eq : originConstant = A := by
  have i0 := integral_of_quadratic (fun x => originCost x (1-x))
    (5/2) (-254/125) (32249/62500) 0 (1/1000) (by norm_num)
    (fun x hx => cost_first hx.1 hx.2)
  have i1 := integral_of_quadratic (fun x => originCost (x+gap) (1-x))
    (5/2) (-248/125) (31249/62500) (1/1000) (41/125) (by norm_num)
    (fun x hx => cost_middle_one hx.1 hx.2)
  have i2 := integral_of_quadratic (fun x => originCost (x+gap) (1-x))
    (1/4) (-127/250) (806/3125) (41/125) (491/500) (by norm_num)
    (fun x hx => cost_middle_two hx.1 hx.2)
  have i3 := integral_of_quadratic (fun x => originCost (x+gap) (1-x))
    (1/2) (-999/1000) (499001/1000000) (491/500) (499/500) (by norm_num)
    (fun x hx => cost_middle_three hx.1 hx.2)
  have i4 := integral_of_quadratic (fun x => originCost (x+gap) (1-x))
    (1/4) (-1/2) (1/4) (499/500) 1 (by norm_num)
    (fun x hx => cost_middle_four hx.1 hx.2)
  have ig := integral_of_quadratic (fun x => originCost x (1-split))
    1 (-203/200) (1029937/2000000) (1/1000) (17/1000) (by norm_num)
    (fun x hx => cost_gap hx.1 hx.2)
  have hc : Continuous (fun x => originCost (x+gap) (1-x)) := by
    unfold originCost activePaths
    fun_prop
  have join1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable (1/1000) (41/125))
    (hc.intervalIntegrable (41/125) (491/500))
  have join2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable (1/1000) (491/500))
    (hc.intervalIntegrable (491/500) (499/500))
  have join3 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable (1/1000) (499/500))
    (hc.intervalIntegrable (499/500) 1)
  unfold originConstant
  have hs : split = (1/1000 : ℝ) := rfl
  have hsg : split + gap = (17/1000 : ℝ) := by norm_num [split, gap]
  rw [hsg, hs, i0]
  have ig' : (∫ x in (1/1000 : ℝ)..(17/1000 : ℝ), originCost x (1-1/1000)) =
      1 * (((17/1000 : ℝ)^3 - (1/1000)^3)/3) +
      (-203/200) * (((17/1000 : ℝ)^2 - (1/1000)^2)/2) +
      (1029937/2000000) * ((17/1000 : ℝ) - 1/1000) := ig
  rw [ig', ← join3, ← join2, ← join1, i1, i2, i3, i4]
  norm_num [A, width, gap]

theorem analyticCutoff_gt_of_integral_bound
    (hIntegral : signedIntegral ≤ integralUpper) : target < analyticCutoff :=
  analyticCutoff_gt_of_bounds (le_of_eq originConstant_eq.symm) hIntegral

end
end LambertGap.Cutoff
