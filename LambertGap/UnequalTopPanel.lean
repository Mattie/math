module

public import LambertGap.CollisionIntegralFormula
public import LambertGap.UnequalProfiles

@[expose] public section

/-! The final panel in the unequal signed integral. -/
namespace LambertGap.UnequalCutoff

open Cutoff

private theorem collisionIntegral_zero_of_short_intervals {t a b c : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < t) (hc : t ≤ c) (hct : c < 2*t) :
    (∫ z in (0 : ℝ)..t, (collisionCost
      (intervalCount 0 a t z + intervalCount b c t z) : ℝ)) = 0 := by
  have h₁ : ⌊a/t⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg ha ht.le, (div_lt_one ht).mpr (hab.trans_lt hb)⟩
  have h₂ : ⌊b/t⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg (ha.trans hab) ht.le, (div_lt_one ht).mpr hb⟩
  have h₃ : ⌊c/t⌋ = 1 := Int.floor_eq_iff.mpr ⟨by
    simpa only [Int.cast_one, one_mul] using (le_div_iff₀ ht).mpr (by simpa using hc),
    (div_lt_iff₀ ht).mpr (by norm_num; exact hct)⟩
  rw [collisionIntegral_of_endpoint_floors ht h₁ h₂ h₃]
  norm_num [collisionCost, min_eq_left hab]

/-- The rows and columns each contribute zero collision savings on the final
root-order panel, leaving only the high-index column allowance. -/
theorem unequalPoleProfile_eq_on_top {t : ℝ} (ht : t ∈ Set.Icc (171/160 : ℝ) (174/160)) :
    unequalPoleProfile t = 174/160-t := by
  have h₁ : 171/160 ≤ t := ht.1
  have h₂ : t ≤ 174/160 := ht.2
  have hR : unequalRowCollision t = 0 := by
    unfold unequalRowCollision
    exact collisionIntegral_zero_of_short_intervals (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
  have hC : unequalColCollision t = 0 := by
    unfold unequalColCollision
    exact collisionIntegral_zero_of_short_intervals (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
  unfold unequalPoleProfile unequalHighProfile
  rw [hR, hC]
  have hr : 3/160+1+8/160-t ≤ 0 := by linarith
  have hc : (0 : ℝ) ≤ 5/160+1+9/160-t := by linarith
  rw [max_eq_right hr, max_eq_left hc,
    min_eq_right (by norm_num : (0 : ℝ) ≤ 1+8/160), zero_add,
    min_eq_right (by linarith : 5/160+1+9/160-t ≤ 1+9/160)]
  simp only [sub_zero, min_self]
  rw [min_eq_left (by linarith)]
  ring

/-- The exact contribution of the final panel to the signed integral. -/
theorem unequalSignedIntegral_top_panel :
    (∫ t in (171/160 : ℝ)..(174/160), t * unequalPoleProfile t) = 387/2048000 := by
  rw [integral_of_quadratic (fun t => t*unequalPoleProfile t) (-1) (174/160) 0
    (171/160) (174/160) (by norm_num) (by
      intro t ht
      rw [unequalPoleProfile_eq_on_top ht]
      ring)]
  norm_num

end LambertGap.UnequalCutoff
