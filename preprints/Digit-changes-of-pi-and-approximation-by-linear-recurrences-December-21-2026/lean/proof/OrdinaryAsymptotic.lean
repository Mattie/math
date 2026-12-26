import OrdinaryCount
import OrdinaryCompare
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace PiClose
open Real Filter
open scoped Topology

noncomputable def ordinaryM (D x : ℝ) : ℝ := ordinaryBudget D (1 / x)

theorem ordinary_M_ratio {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => ordinaryM D x / (x^2 * log x)) atTop (𝓝 D) := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hden : Tendsto (fun x : ℝ => x^2 * log x) atTop atTop := by
    have hsq : Tendsto (fun x : ℝ => x^2) atTop atTop := by
      simpa only [Real.rpow_two] using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2))
    exact hsq.atTop_mul_atTop₀ hlog
  have hd : Tendsto (fun x : ℝ => D + (x^2 * log x)⁻¹) atTop (𝓝 D) := by
    simpa using tendsto_const_nhds.add hden.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hp : 0 < x^2 * log x := mul_pos (by positivity) (Real.log_pos hx)
    apply (le_div_iff₀ hp).mpr
    simpa [ordinaryM, ordinaryBudget, ordinaryScale] using (Nat.le_ceil (D * (x^2 * log x)))
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hp : 0 < x^2 * log x := mul_pos (by positivity) (Real.log_pos hx)
    have h := Nat.ceil_lt_add_one (show 0 ≤ D * (x^2 * log x) from mul_nonneg hD.le hp.le)
    apply (div_le_iff₀ hp).mpr
    rw [add_mul, inv_mul_cancel₀ hp.ne']
    simpa [ordinaryM, ordinaryBudget, ordinaryScale] using h.le

theorem ordinary_M_atTop {D : ℝ} (hD : 0 < D) :
    Tendsto (ordinaryM D) atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  have hbase : Tendsto (fun x : ℝ => D * log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hD
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_atTop.mp hbase) R] with x hx hr
  have hsq : 1 ≤ x^2 := one_le_pow₀ hx.le
  have hmul := mul_le_mul_of_nonneg_right hsq (show 0 ≤ D * log x from mul_nonneg hD.le (Real.log_nonneg hx.le))
  have hceil : D * (x^2 * log x) ≤ ordinaryM D x := by
    simpa [ordinaryM, ordinaryBudget, ordinaryScale] using Nat.le_ceil (D * (x^2 * log x))
  exact hr.trans (by linarith [hmul, hceil])

private theorem log_div_self_to_zero :
    Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)

theorem ordinary_log_M_ratio {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => log (ordinaryM D x) / log x) atTop (𝓝 2) := by
  let r := fun x : ℝ => ordinaryM D x / (x^2 * log x)
  have hr : Tendsto r atTop (𝓝 D) := ordinary_M_ratio hD
  have hlogr : Tendsto (fun x => log (r x)) atTop (𝓝 (log D)) := hr.log hD.ne'
  have hinv := Real.tendsto_log_atTop.inv_tendsto_atTop
  have hsmall : Tendsto (fun x => log (r x) / log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlogr.mul hinv
  have hll : Tendsto (fun x : ℝ => log (log x) / log x) atTop (𝓝 0) :=
    log_div_self_to_zero.comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun x => log (r x) / log x + 2 + log (log x) / log x)
      atTop (𝓝 2) := by
    simpa using (hsmall.add_const 2).add hll
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_atTop.mp (ordinary_M_atTop hD)) 1] with x hx hmx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hlogx := Real.log_pos hx
  have hm : 0 < ordinaryM D x := zero_lt_one.trans_le hmx
  have hprod : ordinaryM D x = r x * (x^2 * log x) := by
    dsimp [r]
    field_simp
  conv_rhs => rw [hprod]
  rw [Real.log_mul (by dsimp [r]; positivity : r x ≠ 0) (by positivity),
    Real.log_mul (by positivity) hlogx.ne', Real.log_pow]
  field_simp
  ring

theorem ordinary_L_ratio {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => log (ordinaryM D x * log (ordinaryM D x)) / log x) atTop (𝓝 2) := by
  have hM := ordinary_M_atTop hD
  have h₁ := ordinary_log_M_ratio hD
  have hlogM := Real.tendsto_log_atTop.comp hM
  have h₂ : Tendsto (fun x => log (log (ordinaryM D x)) / log (ordinaryM D x)) atTop (𝓝 0) :=
    log_div_self_to_zero.comp hlogM
  have h : Tendsto (fun x => log (ordinaryM D x) / log x +
      (log (log (ordinaryM D x)) / log (ordinaryM D x)) *
      (log (ordinaryM D x) / log x)) atTop (𝓝 2) := by simpa using h₁.add (h₂.mul h₁)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_atTop.mp hM) 2] with x hx hm
  have hm₁ : 1 < ordinaryM D x := by linarith
  have hlog := Real.log_pos hm₁
  rw [Real.log_mul (by positivity : ordinaryM D x ≠ 0) hlog.ne']
  field_simp

theorem ordinary_L_scaled {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => x^2 * log (ordinaryM D x * log (ordinaryM D x)) /
      (4 * ordinaryM D x)) atTop (𝓝 (1 / (2 * D))) := by
  have h := (ordinary_L_ratio hD).div ((ordinary_M_ratio hD).const_mul 4)
    (show 4 * D ≠ 0 by positivity)
  have hh : (2 : ℝ) / (4 * D) = 1 / (2 * D) := by ring
  rw [hh] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_atTop.mp (ordinary_M_atTop hD)) 2]
    with x hx hm
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hm₀ : 0 < ordinaryM D x := by linarith
  change ((log (ordinaryM D x * log (ordinaryM D x)) / log x) /
    (4 * (ordinaryM D x / (x^2 * log x)))) = _
  field_simp

end PiClose
