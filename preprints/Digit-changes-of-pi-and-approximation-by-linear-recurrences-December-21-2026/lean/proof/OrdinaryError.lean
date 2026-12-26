import OrdinaryParameterLimits

namespace PiClose
open Real Filter
open scoped Topology

noncomputable def ordinaryError (m t κ : ℝ) : ℝ :=
  30 * t * log (m + 1) / m + 150 / m + 1000 * (t + 1/m) / κ

theorem ordinary_error_scaled {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x =>
      x^2 * ordinaryError (ordinaryM D x) (ordinaryT (ordinaryM D x) x)
        (ordinaryKappa (ordinaryM D x) (ordinaryT (ordinaryM D x) x))) atTop (𝓝 0) := by
  let m := ordinaryM D
  let t := fun x => ordinaryT (m x) x
  let κ := fun x => ordinaryKappa (m x) (t x)
  have h1 := ((((ordinary_T_scaled hD).mul (ordinary_log_M_add_one_ratio hD)).mul
    (ordinary_m_scaled_inv hD)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_mul 30
  simp only [mul_zero] at h1
  have h2 := (ordinary_m_quad_inv hD).const_mul (150 : ℝ)
  have h3 := (((ordinary_T_scaled hD).add (ordinary_m_lin_inv hD)).mul
    (ordinary_kappa_scaled_atTop hD).inv_tendsto_atTop).const_mul 1000
  simp only [mul_zero] at h2 h3
  have h := (h1.add h2).add h3
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_atTop.mp (ordinary_M_atTop hD)) 2]
    with x hx hm
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hm₀ : 0 < m x := by dsimp [m]; linarith
  have hlog := Real.log_pos hx
  change 30 * (x * t x * (log (m x + 1) / log x) * (x^2 * log x / m x) * x⁻¹) +
    150 * (x^2 / m x) + 1000 * ((x * t x + x / m x) * (κ x / x)⁻¹) =
    x^2 * ordinaryError (m x) (t x) (κ x)
  rw [ordinaryError, inv_div]
  field_simp

theorem ordinary_scalar_contradiction {D : ℝ} (hD : 4 < D) :
    ∀ᶠ x : ℝ in atTop,
      2 + ordinaryError (ordinaryM D x) (ordinaryT (ordinaryM D x) x)
        (ordinaryKappa (ordinaryM D x) (ordinaryT (ordinaryM D x) x)) <
      ordinaryA (ordinaryM D x) (ordinaryT (ordinaryM D x) x) := by
  have hD₀ : 0 < D := by linarith
  have hc : 0 < (1/4 - 1/D) / 2 := by
    have h := one_div_lt_one_div_of_lt (show 0 < (4 : ℝ) by norm_num) hD
    linarith
  have he := (ordinary_error_scaled hD₀).eventually (gt_mem_nhds hc)
  filter_upwards [he, ordinary_A_sharp hD, eventually_gt_atTop (0 : ℝ)] with x hx hg hp
  apply lt_of_mul_lt_mul_left _ (sq_nonneg x)
  linarith

end PiClose
