import PiExchangeComplexity.Optimize
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Comparison with the earlier rate and the size of the remaining gap. -/

namespace PiExchange
open Real Filter
open scoped Topology

private theorem logNat_atTop : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The rate in Darling, Theorem D, divided by F tends to zero. -/
theorem earlier_rate_div_F :
    Tendsto (fun N : ℕ => (log N ^ (5/4:ℝ) / log (log N) ^ (3/4:ℝ)) / F N) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (1/4:ℝ) (by norm_num : (0:ℝ) < 1/4))
    |>.tendsto_div_nhds_zero
  refine (h.comp logNat_atTop).congr' ?_
  filter_upwards [logNat_atTop.eventually_gt_atTop 1] with N hn
  have hx : 0 < log N := by linarith
  have hy := log_pos hn
  have hsub := Real.rpow_sub hy (3/4:ℝ) 1
  rw [Real.rpow_one] at hsub
  simp only [Function.comp_apply, F]
  rw [div_div_div_comm, ← Real.rpow_sub hx, ← hsub,
      show (5:ℝ)/4 - 3/2 = -(1/4) by norm_num,
      show (3:ℝ)/4 - 1 = -(1/4) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_neg hy.le, inv_div_inv]

/-- Even the improved digit count is sublinear. -/
theorem F_div_N : Tendsto (fun N : ℕ => F N / N) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => log N ^ (3/2:ℝ) / N) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (3/2:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (h.div_atTop (tendsto_log_atTop.comp logNat_atTop)).congr' ?_
  exact Eventually.of_forall fun _ => div_right_comm ..

/-- The upper bound for the absolute bias tends to 1/2, leaving the limiting question open. -/
theorem bias_bound_limit (c : ℝ) :
    Tendsto (fun N : ℕ => 1/2 - c * F N / N) atTop (𝓝 (1/2 : ℝ)) := by
  simpa only [mul_div_assoc, mul_zero, sub_zero] using
    (tendsto_const_nhds (x := (1/2:ℝ))).sub (F_div_N.const_mul c)

end PiExchange
