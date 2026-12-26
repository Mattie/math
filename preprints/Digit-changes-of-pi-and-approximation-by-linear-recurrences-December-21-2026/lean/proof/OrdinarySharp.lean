import OrdinaryPrecision

namespace PiClose
open Real Filter
open scoped Topology

theorem ordinary_T_eventually_pos {D : ℝ} (hD : 0 < D) :
    ∀ᶠ x : ℝ in atTop, 0 < ordinaryT (ordinaryM D x) x := by
  have h := (ordinary_T_scaled hD).eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (0 : ℝ), h] with x hx ht
  exact pos_of_mul_pos_right ht hx.le

theorem ordinary_L_to_zero {D : ℝ} (hD : 0 < D) :
    Tendsto (fun x => log (ordinaryM D x * log (ordinaryM D x)) /
      (4 * ordinaryM D x)) atTop (𝓝 0) := by
  have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hh := (ordinary_L_scaled hD).mul hinv
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change (x^2 * log (ordinaryM D x * log (ordinaryM D x)) / (4 * ordinaryM D x)) *
    x⁻¹ ^ 2 = _
  field_simp

theorem ordinary_K_pos {m t : ℝ} (hm : exp 1 ≤ m) (ht : 0 ≤ t) :
    0 < ordinaryK m t := by
  have hm₁ : 1 ≤ m := (Real.one_le_exp (by norm_num)).trans hm
  have hlog : 1 ≤ log m := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by positivity) hm
  have hL := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hm₁ hlog)
  apply Nat.succ_le_iff.mp
  apply Nat.le_floor
  norm_num
  positivity

theorem ordinary_A_sharp {D : ℝ} (hD : 4 < D) :
    ∀ᶠ x : ℝ in atTop, (1/4 - 1/D) / 2 ≤
      x^2 * (ordinaryA (ordinaryM D x) (ordinaryT (ordinaryM D x) x) - 2) := by
  let m := ordinaryM D
  let t := fun x => ordinaryT (m x) x
  let L := fun x => log (m x * log (m x)) / (4 * m x)
  have hD₀ : 0 < D := by linarith
  have hcoef : 0 < 1/4 - 1/D := sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hD)
  have hL : Tendsto L atTop (𝓝 0) := ordinary_L_to_zero hD₀
  have hmain : Tendsto (fun x => (x * t x)^2 / 4 * (1 - L x) -
      2 * (x^2 * log (m x * log (m x)) / (4 * m x))) atTop (𝓝 (1/4 - 1/D)) := by
    have h := (((ordinary_T_scaled hD₀).pow 2 |>.div_const 4).mul
      (hL.const_sub (1 : ℝ))).sub ((ordinary_L_scaled hD₀).const_mul 2)
    have hi : (1 : ℝ)^2 / 4 * (1 - 0) - 2 * (1 / (2 * D)) = 1/4 - 1/D := by ring
    rw [hi] at h
    exact h
  have he := hmain.eventually (lt_mem_nhds (show (1/4 - 1/D) / 2 < 1/4 - 1/D by linarith))
  have hL₁ := hL.eventually (gt_mem_nhds zero_lt_one)
  have ht := ordinary_T_eventually_pos hD₀
  filter_upwards [he, hL₁, ht, (tendsto_atTop.mp (ordinary_M_atTop hD₀)) (exp 1)]
    with x hgain hl ht hm
  have hm₁ : 1 < m x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hm
  have hlo := ordinary_A_floor_lower hm₁ ht.le (ordinary_K_pos hm ht.le) hl.le
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hlo 2) (sq_nonneg x)
  have heq : (x * t x)^2 / 4 * (1 - L x) -
      2 * (x^2 * log (m x * log (m x)) / (4 * m x)) =
      x^2 * ((2 + (t x)^2 / 4) * (1 - L x) - 2) := by
    rw [show x^2 * log (m x * log (m x)) / (4 * m x) = x^2 * L x by
      dsimp [L]; ring]
    ring
  rw [heq] at hgain
  exact hgain.le.trans hmul

end PiClose
