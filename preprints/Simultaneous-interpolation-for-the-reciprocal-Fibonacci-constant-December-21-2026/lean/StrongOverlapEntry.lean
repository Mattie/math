module

public import LevelHigh
public import JetNegativeLevels

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology

def strongHighGain (n v j : ℕ) : ℝ :=
  ∑ y ∈ range v, ramp ((j:ℝ)-iLevel n y)

theorem iLevel_zero (n : ℕ) : iLevel n 0 = bLevel n 0 := by
  simp [iLevel]

theorem iLevel_linear {n y : ℕ}
    (hy : negK*(y:ℝ) ≤ (jetLength n:ℝ)+negCount n) :
    iLevel n y = bLevel n 0 + (329/4:ℝ)*y := by
  have h : 0 ≤ (jetLength n:ℝ)+negCount n := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold iLevel bLevel negK at *
  simp only [Nat.cast_zero,mul_zero,sub_zero]
  rw [max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

theorem strong_level_ramp_le (n y : ℕ) {t j : ℝ} (hjt : j ≤ t) :
    ramp (t-j-(389/2:ℝ)*y) ≤
      ramp (t-iLevel n y)+ramp (bLevel n y-j)-ramp (j-iLevel n y) := by
  have hb : bLevel n y ≤ iLevel n y := by
    unfold iLevel
    exact le_add_of_nonneg_right (by positivity)
  by_cases h : j ≤ iLevel n y
  · rw [ramp_of_nonpos (sub_nonpos.mpr h),sub_zero]
    apply max_le (add_nonneg (ramp_nonneg _) (ramp_nonneg _))
    have h₁ := le_ramp (t-iLevel n y)
    have h₂ := le_ramp (bLevel n y-j)
    unfold iLevel at h₁ ⊢
    linarith
  · have h' : iLevel n y ≤ j := le_of_not_ge h
    rw [ramp_of_nonneg (sub_nonneg.mpr h'),ramp_of_nonneg (sub_nonneg.mpr (h'.trans hjt)),
      ramp_of_nonpos (sub_nonpos.mpr (hb.trans h')),add_zero]
    apply max_le <;> nlinarith [Nat.cast_nonneg (α:=ℝ) y]

theorem strong_loss_highGain_le (n v t j : ℕ) (hjt : t ≤ j) :
    loss n v t+strongHighGain n v j ≤ (v:ℝ)*j := by
  rw [loss,strongHighGain,← sum_add_distrib,← show ∑ _y ∈ range v, (j:ℝ) = (v:ℝ)*j by simp]
  apply sum_le_sum
  intro y _
  by_cases h : (j:ℝ) ≤ iLevel n y
  · rw [ramp_of_nonpos (sub_nonpos.mpr h),add_zero]
    exact (min_le_left ..).trans (Nat.cast_le.mpr hjt)
  · rw [ramp_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    linarith [min_le_right (t:ℝ) (iLevel n y)]

theorem strong_left_hole_slack {s t B a k : ℝ} (h : t ≤ s) (hs : s ≤ B)
    (hk : 0 < k) (ha : k ≤ a) :
    (B-s)^2/k ≤ (B-t)^2/k-(s-t)^2/a := by
  have ha' : 0 < a := hk.trans_le ha
  have hsq := sq_nonneg (s-t)
  have hadd := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)
  apply (le_sub_iff_add_le).2
  have hm : (s-t)^2/a ≤ (s-t)^2/k := div_le_div_of_nonneg_left hsq hk ha
  refine (add_le_add_right hm _).trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hk.le
  nlinarith only [hadd]

end FibFrame.Gates
