import OrdinaryKappa

namespace PiClose
open Real Filter
open scoped Topology

theorem ordinary_m_div_sq_atTop {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => ordinaryM D x / x^2) atTop atTop := by
  have hD₂ : 0 < D / 2 := by positivity
  have h := (ordinary_M_ratio hD).eventually (lt_mem_nhds (show D / 2 < D by linarith))
  refine tendsto_atTop.mpr fun R => ?_
  have hlog := Real.tendsto_log_atTop.const_mul_atTop hD₂
  filter_upwards [eventually_gt_atTop (1 : ℝ), h, (tendsto_atTop.mp hlog) R] with x hx hr hR
  have hl := Real.log_pos hx
  refine hR.trans (le_trans (mul_le_mul_of_nonneg_right hr.le hl.le) ?_)
  apply le_of_eq
  field_simp

theorem ordinary_kappa_scaled_atTop {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => ordinaryKappa (ordinaryM D x) (ordinaryT (ordinaryM D x) x) / x)
      atTop atTop := by
  let c := exp (-(1/50 : ℝ)) / 2
  have hc : 0 < c := by positivity
  have hs := Real.tendsto_sqrt_atTop.comp (ordinary_m_div_sq_atTop hD)
  have hcl := hs.const_mul_atTop hc
  refine tendsto_atTop.mpr fun R => ?_
  filter_upwards [(tendsto_atTop.mp hcl) R, eventually_gt_atTop (1 : ℝ),
    (tendsto_atTop.mp (ordinary_M_atTop hD)) (exp 3), ordinary_T_eventually_pos hD]
    with x hxR hx hm ht
  let m := ordinaryM D x
  let t := ordinaryT m x
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hm₀ : 0 < m := (Real.exp_pos _).trans_le hm
  have hlog : 1 ≤ log m := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((Real.exp_le_exp.mpr (by norm_num)).trans hm)
  have hlo := (ordinary_kappa_bounds hm ht.le).1
  change c * sqrt (m / x^2) ≥ R at hxR
  change R ≤ ordinaryKappa m t / x
  have hsqrt : sqrt (m / x^2) = sqrt m / x := by
    rw [Real.sqrt_div hm₀.le, Real.sqrt_sq hx₀.le]
  refine hxR.trans ?_
  rw [hsqrt, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_mul_of_one_le_right hm₀.le hlog)) hc.le).trans hlo) hx₀.le

theorem ordinary_m_lin_inv {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => x / ordinaryM D x) atTop (𝓝 0) := by
  have h := (ordinary_m_quad_inv hD).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change (x^2 / ordinaryM D x) * x⁻¹ = _
  field_simp

theorem ordinary_log_K_scaled {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => x * log (ordinaryK (ordinaryM D x) (ordinaryT (ordinaryM D x) x)) /
      ordinaryM D x) atTop (𝓝 (1/2)) := by
  let m := ordinaryM D
  let t := fun x => ordinaryT (m x) x
  let L := fun x => log (m x * log (m x))
  have hL₀ : Tendsto (fun x => (x^2 * L x / (4 * m x)) * x⁻¹) atTop (𝓝 0) := by
    simpa using (ordinary_L_scaled hD).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hL : Tendsto (fun x => x * L x / (4 * m x)) atTop (𝓝 0) := by
    apply hL₀.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  have hu : Tendsto (fun x => x * t x / 2 + x * L x / (4 * m x)) atTop (𝓝 (1/2)) := by
    simpa using ((ordinary_T_scaled hD).div_const 2).add hL
  have hl : Tendsto (fun x => x * t x / 2 + x * L x / (4 * m x) -
      log 2 * (x / m x)) atTop (𝓝 (1/2)) := by
    simpa using hu.sub ((ordinary_m_lin_inv hD).const_mul (log 2))
  have hineq : ∀ᶠ x : ℝ in atTop,
      x * t x / 2 + x * L x / (4 * m x) - log 2 * (x / m x) ≤
        x * log (ordinaryK (m x) (t x)) / m x ∧
      x * log (ordinaryK (m x) (t x)) / m x ≤ x * t x / 2 + x * L x / (4 * m x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_atTop.mp (ordinary_M_atTop hD)) (exp 3), ordinary_T_eventually_pos hD]
      with x hx hm ht
    have hm₀ : 0 < m x := (Real.exp_pos _).trans_le hm
    have h := ordinary_log_K_bounds hm ht.le
    have heq : x * (m x * t x / 2 + L x / 4) / m x =
        x * t x / 2 + x * L x / (4 * m x) := by field_simp
    constructor
    · have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 hx.le) hm₀.le
      change x * (m x * t x / 2 + L x / 4 - log 2) / m x ≤ _ at hh
      rw [mul_sub, sub_div, heq] at hh
      convert hh using 1
      ring
    · have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 hx.le) hm₀.le
      change _ ≤ x * (m x * t x / 2 + L x / 4) / m x at hh
      rwa [heq] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hineq.mono fun _ h => h.1) (hineq.mono fun _ h => h.2)

theorem ordinary_log_U_scaled {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => x * log (ordinaryU (ordinaryM D x) (ordinaryT (ordinaryM D x) x)))
      atTop (𝓝 1) := by
  let m := ordinaryM D
  let t := fun x => ordinaryT (m x) x
  have h0 := ordinary_T_scaled hD
  have hu := h0.add (ordinary_m_lin_inv hD)
  rw [add_zero] at hu
  have hineq : ∀ᶠ x : ℝ in atTop, x * t x ≤ x * log (ordinaryU (m x) (t x)) ∧
      x * log (ordinaryU (m x) (t x)) ≤ x * t x + x / m x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_atTop.mp (ordinary_M_atTop hD)) 1]
      with x hx hm
    have hm₀ : 0 < m x := zero_lt_one.trans_le hm
    have h := ordinary_log_U_bounds hm₀.le (t := t x)
    have hdiv : 1 / (50 * (m x + 1)) ≤ 1 / m x :=
      one_div_le_one_div_of_le hm₀ (by linarith)
    refine ⟨mul_le_mul_of_nonneg_left h.1 hx.le, ?_⟩
    have hh := mul_le_mul_of_nonneg_left (h.2.trans (add_le_add_right hdiv _)) hx.le
    simpa [mul_add, div_eq_mul_inv] using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hu
    (hineq.mono fun _ h => h.1) (hineq.mono fun _ h => h.2)

theorem ordinary_kappa_lt_K {D : ℝ} (hD : 0 < D) :
    ∀ᶠ x : ℝ in atTop,
      ordinaryKappa (ordinaryM D x) (ordinaryT (ordinaryM D x) x) <
      ordinaryK (ordinaryM D x) (ordinaryT (ordinaryM D x) x) := by
  let m := ordinaryM D
  let t := fun x => ordinaryT (m x) x
  let k := fun x => (ordinaryK (m x) (t x) : ℝ)
  have h := (ordinary_log_U_scaled hD).sub (ordinary_log_K_scaled hD)
  have hh := h.eventually (lt_mem_nhds (show (1/4 : ℝ) < 1 - 1/2 by norm_num))
  have hsmall₀ : Tendsto (fun x => log 2 * (x / m x)) atTop (𝓝 0) := by
    simpa using (ordinary_m_lin_inv hD).const_mul (log 2)
  have hsmall := hsmall₀.eventually (gt_mem_nhds (show (0 : ℝ) < 1/4 by norm_num))
  filter_upwards [hh, hsmall, eventually_gt_atTop (0 : ℝ), ordinary_T_eventually_pos hD,
    (tendsto_atTop.mp (ordinary_M_atTop hD)) (exp 3)] with x hx1 hx2 hx ht hm
  have hm₀ : 0 < m x := (Real.exp_pos _).trans_le hm
  have hu := ordinary_U_pos hm₀.le (t := t x)
  have hK : 0 < k x := by
    change (0 : ℝ) < ordinaryK (m x) (t x)
    exact_mod_cast ordinary_K_pos ((Real.exp_le_exp.mpr (by norm_num)).trans hm) ht.le
  have hlog : log 2 + log (k x) < m x * log (ordinaryU (m x) (t x)) := by
    change 1/4 < x * log (ordinaryU (m x) (t x)) - x * log (k x) / m x at hx1
    change log 2 * (x / m x) < 1/4 at hx2
    have heq : (x / m x) * (m x * log (ordinaryU (m x) (t x))) =
        x * log (ordinaryU (m x) (t x)) := by field_simp
    apply (lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ x / m x))
    rw [mul_add, heq]
    have heq' : x / m x * log (k x) = x * log (k x) / m x := by ring
    rw [heq']
    linarith
  have hratio : 2 * k x < ordinaryU (m x) (t x) ^ (m x) := by
    rw [Real.rpow_def_of_pos hu, ← Real.exp_log (mul_pos (by norm_num) hK),
      Real.log_mul (by norm_num) hK.ne']
    exact Real.exp_lt_exp.mpr (by linarith)
  unfold ordinaryKappa
  change 2 * k x ^ 2 / ordinaryU (m x) (t x) ^ (m x) < k x
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [mul_lt_mul_of_pos_left hratio hK]

end PiClose
