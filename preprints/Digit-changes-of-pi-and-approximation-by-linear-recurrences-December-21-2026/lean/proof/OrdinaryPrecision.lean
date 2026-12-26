import OrdinaryAsymptotic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace PiClose
open Real Filter
open scoped Topology

noncomputable def ordinaryLogTarget (m x : ℝ) : ℝ :=
  log (1 + 1 / x) - 4 * log (m + 1) / m

noncomputable def ordinaryRho (m x : ℝ) : ℚ :=
  (ordinary_exists_rational_log (g := ordinaryLogTarget m x)
    (δ := 1 / (max 1 (m + 1))^4) (by positivity)).choose

noncomputable def ordinaryT (m x : ℝ) : ℝ := log (ordinaryRho m x : ℝ)

theorem ordinary_rho_bounds (m x : ℝ) :
    0 < (ordinaryRho m x : ℝ) ∧
    ordinaryLogTarget m x - 1 / (max 1 (m + 1))^4 ≤ ordinaryT m x ∧
    ordinaryT m x ≤ ordinaryLogTarget m x :=
  (ordinary_exists_rational_log (g := ordinaryLogTarget m x)
    (δ := 1 / (max 1 (m + 1))^4) (by positivity)).choose_spec

theorem ordinary_m_scaled_inv {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => x^2 * log x / ordinaryM D x) atTop (𝓝 D⁻¹) := by
  simpa [inv_div] using (ordinary_M_ratio hD).inv₀ hD.ne'

theorem ordinary_m_quad_inv {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => x^2 / ordinaryM D x) atTop (𝓝 0) := by
  have h := (ordinary_m_scaled_inv hD).mul Real.tendsto_log_atTop.inv_tendsto_atTop
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  change (x^2 * log x / ordinaryM D x) * (log x)⁻¹ = _
  have hxlog := Real.log_pos hx
  field_simp

theorem ordinary_log_M_add_one_ratio {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => log (ordinaryM D x + 1) / log x) atTop (𝓝 2) := by
  have hM := ordinary_M_atTop hD
  have he : Tendsto (fun x => log (1 + (ordinaryM D x)⁻¹)) atTop (𝓝 0) := by
    have h := hM.inv_tendsto_atTop.const_add (1 : ℝ)
    simpa using (h.log (by norm_num : (1 : ℝ) + 0 ≠ 0))
  have he' := he.mul Real.tendsto_log_atTop.inv_tendsto_atTop
  have hl := (ordinary_log_M_ratio hD).add he'
  simp only [zero_mul, add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_atTop.mp hM) 2] with x hx hm
  have hm₀ : 0 < ordinaryM D x := by linarith
  have hp : 0 < 1 + (ordinaryM D x)⁻¹ := by positivity
  have hlog : log (ordinaryM D x + 1) =
      log (ordinaryM D x) + log (1 + (ordinaryM D x)⁻¹) := by
    rw [← Real.log_mul hm₀.ne' hp.ne']
    congr 1
    field_simp
  rw [hlog]
  simp only [div_eq_mul_inv, add_mul, Pi.inv_apply]

theorem ordinary_T_scaled {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => x * ordinaryT (ordinaryM D x) x) atTop (𝓝 1) := by
  let m := ordinaryM D
  have hM := ordinary_M_atTop hD
  have hg := Real.tendsto_mul_log_one_add_div_atTop 1
  have hd : Tendsto (fun x => x * (4 * log (m x + 1) / m x)) atTop (𝓝 0) := by
    have h := (((ordinary_log_M_add_one_ratio hD).mul (ordinary_m_scaled_inv hD)).mul
      tendsto_inv_atTop_zero).const_mul (4 : ℝ)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_atTop.mp hM) 2] with x hx hm
    have hx₀ : 0 < x := zero_lt_one.trans hx
    have hm₀ : 0 < m x := by dsimp [m]; linarith
    have hlog := Real.log_pos hx
    change 4 * (log (m x + 1) / log x * (x^2 * log x / m x) * x⁻¹) = _
    field_simp
  have he : Tendsto (fun x => x * (1 / (max 1 (m x + 1))^4)) atTop (𝓝 0) := by
    have hu := ordinary_m_quad_inv hD
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      positivity
    · filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_atTop.mp hM) 2] with x hx hm
      have hx₀ : 0 < x := zero_lt_one.trans hx
      have hm₀ : 0 < m x := by dsimp [m]; linarith
      have hm₁ : 1 ≤ m x := by dsimp [m]; linarith
      have hmx : m x ≤ (max 1 (m x + 1))^4 := by
        have hbase : 1 ≤ max 1 (m x + 1) := le_max_left _ _
        calc
          _ ≤ max 1 (m x + 1) := by
            linarith [le_max_right 1 (m x + 1)]
          _ ≤ _ := by
            simpa using pow_le_pow_right₀ hbase (show 1 ≤ 4 by norm_num)
      apply le_trans (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le hm₀ hmx) hx₀.le)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hm₀.le
  have hhi : Tendsto (fun x => x * ordinaryLogTarget (m x) x) atTop (𝓝 1) := by
    simpa [ordinaryLogTarget, mul_sub] using hg.sub hd
  have hlo : Tendsto (fun x => x * (ordinaryLogTarget (m x) x - 1 / (max 1 (m x + 1))^4))
      atTop (𝓝 1) := by
    simpa [mul_sub] using hhi.sub he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_left (ordinary_rho_bounds (m x) x).2.1 hx.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_left (ordinary_rho_bounds (m x) x).2.2 hx.le

theorem ordinary_T_to_zero {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => ordinaryT (ordinaryM D x) x) atTop (𝓝 0) := by
  have h := (ordinary_T_scaled hD).mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change (x * ordinaryT (ordinaryM D x) x) * x⁻¹ = _
  field_simp

end PiClose
