module

public import MassLateEight

@[expose] public section

noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric
set_option maxHeartbeats 4000000

def lateEightFarWeight (n d : ℕ) := lateEightWeight n d+(2:ℝ)*rankRamp c (8/5) n d
def lateEightFarCoefficient : ℝ := lateEightCoefficient+(128/75)*(c:ℝ)^3

theorem lateEightFar_le_limit (hz : 0 < (z:ℝ)-(b:ℝ)) :
    (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ)+(sharedBonus:ℝ)+(lateEightBonus:ℝ)+(lateEightFarBonus:ℝ) ≤
      MeasureScout.Density.c*lateEightFarCoefficient := by
  have hs : (lateEightFarBonus:ℝ) = (FibonacciMass.rho:ℝ)*((128/75)*(c:ℝ)^3) := by
    unfold lateEightFarBonus FibonacciMass.rho
    push_cast
    ring
  rw [hs,lateEightFarCoefficient,mul_add MeasureScout.Density.c]
  refine add_le_add (lateEight_le_limit hz) (mul_le_mul_of_nonneg_right FibonacciMass.rho_le ?_)
  norm_num [c]

theorem weighted_lateEightFar_lim (hz : 0 < (z:ℝ)-(b:ℝ)) (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n,primaryAtom d*lateEightFarWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*lateEightFarCoefficient)) := by
  have h₀ := weighted_lateEight_lim hz D
  have h₁ := weightedRamp_lim (K:=100) (A:=(c:ℝ)) (L:=8/5)
    (by norm_num [c]) (by norm_num) (by norm_num [c]) D
  have h := h₀.add (h₁.const_mul (2:ℝ))
  have he : MeasureScout.Density.c*lateEightCoefficient+
      (2:ℝ)*(MeasureScout.Density.c*(8/5)^2*(c:ℝ)^3/3) = MeasureScout.Density.c*lateEightFarCoefficient := by
    unfold lateEightFarCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [← mul_div_assoc,← add_div]
  congr 1
  unfold ranks weightedRamp
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by unfold lateEightFarWeight; ring

theorem lateEightFar_prior_from_counts (hz : 0 < (z:ℝ) - (b:ℝ)) (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, lateEightFarWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ)+(sharedBonus:ℝ)+(lateEightBonus:ℝ)+(lateEightFarBonus:ℝ)-ε ≤
        (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_lateEightFar_lim hz D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ)+(sharedBonus:ℝ)+(lateEightBonus:ℝ)+(lateEightFarBonus:ℝ)-ε <
      MeasureScout.Density.c*lateEightFarCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) (lateEightFar_le_limit hz)
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*lateEightFarWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*lateEightFarWeight n d) -
      (C:ℝ)*∑ d ∈ ranks D n,primaryAtom d ≤ ∑ d ∈ ranks D n,primaryAtom d*(ell d:ℝ) := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro d hd
    rw [mul_comm (C:ℝ),← mul_sub]
    exact mul_le_mul_of_nonneg_left (hEll d hd) (primaryAtom_nonneg d)
  have hcap : ∑ d ∈ ranks D n,primaryAtom d ≤ rankPrefix (100*n) := by
    rw [prefix_eq]
    apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => primaryAtom_nonneg d)
    intro d hd
    obtain ⟨hd1,hd2⟩ := mem_Ioc.mp hd
    exact mem_Ioc.mpr ⟨(Nat.zero_le D).trans_lt hd1,hd2⟩
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α:=ℝ) C)) _).trans hsum

end FibonacciMassCross
