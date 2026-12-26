import OrdinaryParameterLimits

namespace PiClose
open Real Filter
open scoped Topology

noncomputable def ordinaryLambdaO (m t : ℝ) : ℝ :=
  exp (log (ordinaryK m t) / m - log (ordinaryU m t))

noncomputable def ordinaryLambda (m t w : ℝ) : ℝ :=
  ((ordinaryK m t : ℝ) * w / (ordinaryKappa m t * (ordinaryU m t)^m)) ^ (1 / (m + 1))

noncomputable def ordinaryAf (m : ℝ) : ℝ := exp (3 * log (m + 1) / (m + 1))

noncomputable def ordinaryAllowanceO (m t : ℝ) : ℝ :=
  exp (3 * log (m + 1) / m) * ordinaryLambdaO m t

noncomputable def ordinaryAllowance (m t w : ℝ) : ℝ := ordinaryAf m * ordinaryLambda m t w

theorem ordinary_mean_simplify {m t E lo lk lK a : ℝ}
    (hm : 1 ≤ m) (ht : 0 ≤ t) (hE : 0 ≤ E)
    (hlo : 0 ≤ lo) (hₒκ : lo ≤ lk) (hκK : lk ≤ lK) (hK : lK ≤ 1)
    (ha : 1 ≤ a) (hlambda : 1 - lo ≤ 2 * t)
    (ha₁ : a - 1 ≤ 6 * log (m + 1) / m)
    (hE₁ : E ≤ 9 * t * log (m + 1) / m) :
    (1 + m * lo * (1 + E) + (m + 1) * a * (lK - lk)) / (m + 2) ≤
      1 + 30 * t * log (m + 1) / m := by
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hl := Real.log_nonneg (show 1 ≤ m + 1 by linarith)
  have hlambda₁ := hₒκ.trans (hκK.trans hK)
  have hmain : (1 + m * lo * (1 + E) + (m + 1) * a * (lK - lk)) / (m + 2) ≤
      1 + E + (a - 1) * (1 - lo) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hEl := mul_le_mul_of_nonneg_right hlambda₁ hE
    have hEprod := mul_le_mul_of_nonneg_left hEl hm₀.le
    have hgap := mul_le_mul_of_nonneg_left (show lK - lk ≤ 1 - lo by linarith)
      (show 0 ≤ (m + 1) * a by positivity)
    have hplus := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hlambda₁)
    nlinarith
  have h₂ := mul_le_mul ha₁ hlambda
    (sub_nonneg.mpr hlambda₁) (show 0 ≤ 6 * log (m + 1) / m by positivity)
  have htl : 0 ≤ t * log (m + 1) / m := by positivity
  apply hmain.trans
  calc
    _ ≤ 1 + (9 * t * log (m + 1) / m) + (6 * log (m + 1) / m) * (2 * t) := by linarith
    _ = 1 + 21 * (t * log (m + 1) / m) := by ring
    _ ≤ 1 + 30 * (t * log (m + 1) / m) := by linarith
    _ = _ := by ring

theorem ordinary_A_power_identity {m t : ℝ} (hm : 0 < m) (hK : 0 < ordinaryK m t) :
    (ordinaryK m t : ℝ) * (ordinaryA m t)^m / (1 + exp t)^m = 1 := by
  let k : ℝ := ordinaryK m t
  let V : ℝ := 1 + exp t
  have hk : 0 < k := by
    change (0 : ℝ) < ordinaryK m t
    exact_mod_cast hK
  have hV : 0 < V := by positivity
  have hkp : 0 < k ^ (-1 / m) := by positivity
  change k * (V * k ^ (-1 / m))^m / V^m = 1
  rw [Real.mul_rpow hV.le hkp.le, ← Real.rpow_mul hk.le]
  have he : (-1 / m) * m = -1 := by field_simp
  rw [he, Real.rpow_neg_one]
  field_simp

theorem ordinary_scalar_error_bound {m t u κ k A V : ℝ}
    (hm : 4 ≤ m) (ht : 0 ≤ t) (hu₀ : 0 < u) (hu : u ≤ 4)
    (hlogu₀ : 0 ≤ log u) (hlogu : log u ≤ 2 * t)
    (hκ : 1 ≤ κ) (hk : 1 ≤ k) (hlogk : log k ≤ m)
    (hA₀ : 0 ≤ A) (hA : A ≤ 4) (hV : V ≤ 4)
    (hgap : (V - 1) * (m / ((m + 2) * u)) ≤ 1) :
    let G := 1 + 30 * t * log (m + 1) / m
    let P := 2 / (m + 2)
    let W := m / ((m + 2) * u)
    let X := 2 * A^2 / (log 2 * (m+2)) + log 2 / (κ * (m+2)) +
      2 * (log (256 * k^2) + V) / m^2
    G + (V * W - W) + X + 32 * P + (6 * u / κ) * (G - W) ≤
      2 + (30 * t * log (m + 1) / m + 150 / m + 1000 * (t + 1/m) / κ) := by
  dsimp only
  have hm₀ : 0 < m := by linarith
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ
  have hL₀ : 0 < log 2 := by positivity
  have hlog : log (m + 1) ≤ m := by
    have h := Real.log_le_sub_one_of_pos (show 0 < m + 1 by positivity)
    linarith
  have hel : 30 * t * log (m + 1) / m ≤ 30 * t := by
    apply (div_le_iff₀ hm₀).mpr
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hu₁ : 1 ≤ u := by
    simpa [Real.exp_log hu₀] using Real.exp_le_exp.mpr hlogu₀
  have hi : 1 - 1/u ≤ 2 * t := by
    have h := Real.one_sub_le_exp_neg (log u)
    rw [Real.exp_neg, Real.exp_log hu₀] at h
    rw [one_div]
    linarith
  have hwgap : 1 - m / ((m + 2) * u) ≤ 2 * t + 2/m := by
    have hh : 1 / u * (2 / (m + 2)) ≤ 2/m := by
      have hiu : 1/u ≤ 1 := (div_le_one hu₀).mpr hu₁
      calc
        _ ≤ 1 * (2 / (m + 2)) := mul_le_mul_of_nonneg_right hiu (by positivity)
        _ ≤ _ := by simpa using div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hm₀ (show m ≤ m + 2 by linarith)
    have he : 1 - m / ((m + 2) * u) = (1 - 1/u) + 1/u * (2/(m+2)) := by
      field_simp
      ring
    linarith
  have hclear : (6 * u / κ) * (1 + 30 * t * log (m + 1) / m - m / ((m + 2) * u))
      ≤ 1000 * (t + 1/m) / κ := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right hκ₀).mpr
    have hb : 1 + 30 * t * log (m + 1) / m - m / ((m + 2) * u) ≤ 32 * (t + 1/m) := by
      have hmi : 0 ≤ m⁻¹ := by positivity
      simp only [div_eq_mul_inv] at hel hwgap ⊢
      linarith
    have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ 6 * u by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (show 6 * u ≤ 24 by linarith)
      (show 0 ≤ 32 * (t + 1/m) by positivity)
    linarith [show 0 ≤ t + 1/m by positivity]
  have hsimp : 2 * A^2 / (log 2 * (m + 2)) ≤ 50/m := by
    have hA₂ := pow_le_pow_left₀ hA₀ hA 2
    have hL := Real.log_two_gt_d9
    apply (div_le_div_iff₀ (by positivity) hm₀).mpr
    nlinarith [mul_le_mul_of_nonneg_right hA₂ hm₀.le,
      mul_le_mul_of_nonneg_right (show (0.69 : ℝ) ≤ log 2 by linarith) (show 0 ≤ m + 2 by positivity)]
  have hrow : log 2 / (κ * (m + 2)) ≤ 1/m := by
    apply (div_le_div_iff₀ (by positivity) hm₀).mpr
    nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_right hκ (show 0 ≤ m + 2 by positivity),
      mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hm₀.le]
  have hcircle : 2 * (log (256 * k^2) + V) / m^2 ≤ 10/m := by
    have hk₀ : 0 < k := zero_lt_one.trans_le hk
    rw [Real.log_mul (by norm_num : (256 : ℝ) ≠ 0) (by positivity),
      Real.log_pow, show (256:ℝ) = 2^8 by norm_num, Real.log_pow]
    norm_num
    apply (div_le_div_iff₀ (by positivity) hm₀).mpr
    have hh : 2 * (8 * log 2 + 2 * log k + V) ≤ 10 * m := by
      linarith [Real.log_two_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_right hh hm₀.le]
  have hp : 32 * (2 / (m + 2)) ≤ 64/m := by
    rw [← mul_div_assoc]
    norm_num
    exact div_le_div_of_nonneg_left (by norm_num) hm₀ (by linarith)
  have hremain : 0 ≤ m⁻¹ := by positivity
  have hgap' : V * (m / ((m + 2) * u)) - m / ((m + 2) * u) ≤ 1 := by
    simpa only [sub_mul, one_mul] using hgap
  simp only [div_eq_mul_inv] at hclear hsimp hrow hcircle hp hgap' ⊢
  linarith

end PiClose
