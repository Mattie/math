import OrdinaryScalars

namespace PiClose
open Real Filter
open scoped Topology

theorem ordinary_log_frac_scaled {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => x * (log (ordinaryM D x + 1) / ordinaryM D x)) atTop (𝓝 0) := by
  have h := ((ordinary_log_M_add_one_ratio hD).mul (ordinary_m_scaled_inv hD)).mul
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hxp : 0 < x := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  change log (ordinaryM D x + 1) / log x *
    (x^2 * log x / ordinaryM D x) * x⁻¹ = _
  field_simp

structure OrdinaryRegular (m t : ℝ) : Prop where
  m_exp : exp 3 ≤ m
  m_large : 16 ≤ m
  t_pos : 0 < t
  u_near : log (ordinaryU m t) ≤ 2 * t
  exp_near : exp (2 * t) ≤ 2
  logK_small : log (ordinaryK m t) / m ≤ 3 * t / 4
  allowance_small : 3 * log (m + 1) / m ≤ t / 8
  kappa_large : 1 ≤ ordinaryKappa m t
  kappa_lt_K : ordinaryKappa m t < ordinaryK m t

theorem ordinary_regular_eventually {D : ℝ} (hD : 0 < D) :
    ∀ᶠ x : ℝ in atTop, OrdinaryRegular (ordinaryM D x) (ordinaryT (ordinaryM D x) x) := by
  let m := ordinaryM D
  let t := fun x => ordinaryT (m x) x
  have hMk := ordinary_M_atTop hD
  have hT := (ordinary_T_scaled hD).eventually (lt_mem_nhds (show (7/8 : ℝ) < 1 by norm_num))
  have hU := (ordinary_log_U_scaled hD).eventually (gt_mem_nhds (show (1 : ℝ) < 3/2 by norm_num))
  have hK := (ordinary_log_K_scaled hD).eventually (gt_mem_nhds (show (1/2 : ℝ) < 5/8 by norm_num))
  have hL := (ordinary_log_frac_scaled hD).eventually (gt_mem_nhds (show (0 : ℝ) < 1/48 by norm_num))
  have hE₀ : Tendsto (fun x => exp (2 * t x)) atTop (𝓝 1) := by
    have ht₀ : Tendsto (fun x => 2 * t x) atTop (𝓝 0) := by
      simpa using (ordinary_T_to_zero hD).const_mul (2 : ℝ)
    simpa only [Real.exp_zero, Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp ht₀
  have hE := hE₀.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  have hκ := (tendsto_atTop.mp (ordinary_kappa_scaled_atTop hD)) 1
  filter_upwards [hT, hU, hK, hL, hE, hκ, (tendsto_atTop.mp hMk) 16,
    (tendsto_atTop.mp hMk) (exp 3), eventually_gt_atTop (1 : ℝ),
    ordinary_T_eventually_pos hD, ordinary_kappa_lt_K hD]
    with x ht hu hk hl he hκ hm hm' hx htp hκK
  have hxp : 0 < x := zero_lt_one.trans hx
  have hκ₁ : 1 ≤ ordinaryKappa (m x) (t x) := hx.le.trans (by simpa using (le_div_iff₀ hxp).mp hκ)
  refine ⟨hm', hm, htp, ?_, he.le, ?_, ?_, hκ₁, hκK⟩
  · apply le_of_mul_le_mul_left _ hxp
    change x * log (ordinaryU (m x) (t x)) < 3/2 at hu
    change 7/8 < x * t x at ht
    linarith only [hu, ht]
  · apply le_of_mul_le_mul_left _ hxp
    change x * log (ordinaryK (m x) (t x)) / m x < 5/8 at hk
    change 7/8 < x * t x at ht
    rw [mul_div_assoc, ← mul_div_assoc x _ (m x)]
    linarith only [hk, ht]
  · apply le_of_mul_le_mul_left _ hxp
    change x * (log (m x + 1) / m x) < 1/48 at hl
    change 7/8 < x * t x at ht
    rw [mul_div_assoc]
    convert show 3 * (x * (log (m x + 1) / m x)) ≤ (x * t x) / 8 by linarith using 1 <;> ring

theorem OrdinaryRegular.scalarBounds {m t : ℝ} (h : OrdinaryRegular m t) :
    let u := ordinaryU m t
    let κ := ordinaryKappa m t
    let k := (ordinaryK m t : ℝ)
    let A := ordinaryA m t
    let V := 1 + exp t
    let G := 1 + 30 * t * log (m + 1) / m
    let P := 2 / (m + 2)
    let W := m / ((m + 2) * u)
    let X := 2 * A^2 / (log 2 * (m+2)) + log 2 / (κ * (m+2)) +
      2 * (log (256 * k^2) + V) / m^2
    G + (V * W - W) + X + 32 * P + (6 * u / κ) * (G - W) ≤
      2 + (30 * t * log (m + 1) / m + 150 / m + 1000 * (t + 1/m) / κ) := by
  dsimp only
  have hm : 0 < m := by linarith [h.m_large]
  have hu := ordinary_U_pos hm.le (t := t)
  have hlogu := (ordinary_log_U_bounds hm.le (t := t)).1
  have hu₂ : ordinaryU m t ≤ 2 := by
    simpa [Real.exp_log hu] using (Real.exp_le_exp.mpr h.u_near).trans h.exp_near
  have hK : 0 < ordinaryK m t :=
    ordinary_K_pos ((Real.exp_le_exp.mpr (by norm_num)).trans h.m_exp) h.t_pos.le
  have hK₁ : (1 : ℝ) ≤ ordinaryK m t := by exact_mod_cast hK
  have ht₁ : t ≤ 1 := by
    have hs : (2 : ℝ) ≤ exp 2 := calc
      _ = exp (log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (Real.log_two_lt_d9.le.trans (by norm_num))
    linarith [Real.exp_le_exp.mp (h.exp_near.trans hs)]
  have hlogK : log (ordinaryK m t) ≤ m :=
    (div_le_one hm).mp (h.logK_small.trans (by linarith))
  have hV₀ : 0 ≤ 1 + exp t := by positivity
  have hV : 1 + exp t ≤ 4 := by
    have hh := (Real.exp_le_exp.mpr (show t ≤ 2*t by linarith [h.t_pos])).trans h.exp_near
    linarith
  have hA₀ : 0 ≤ ordinaryA m t := by unfold ordinaryA; positivity
  have hA : ordinaryA m t ≤ 4 := by
    have hkpow := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 by norm_num) hK₁
      (show -1 / m ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) hm.le)
    rw [Real.one_rpow] at hkpow
    unfold ordinaryA
    exact (mul_le_mul_of_nonneg_left hkpow hV₀).trans (by simpa using hV)
  have hgap : (1 + exp t - 1) * (m / ((m + 2) * ordinaryU m t)) ≤ 1 := by
    have heu := Real.exp_le_exp.mpr hlogu
    rw [Real.exp_log hu] at heu
    rw [add_sub_cancel_left, ← mul_div_assoc, div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_right heu hm.le).trans (by nlinarith)
  exact ordinary_scalar_error_bound (by linarith [h.m_large]) h.t_pos.le hu
    (hu₂.trans (by norm_num)) (h.t_pos.le.trans hlogu) h.u_near h.kappa_large
    hK₁ hlogK hA₀ hA hV hgap

end PiClose
