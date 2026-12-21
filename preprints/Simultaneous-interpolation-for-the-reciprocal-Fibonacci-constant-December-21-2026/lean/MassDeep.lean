module

public import IndexLateEightFarMass
public import MassDeepSix
public import MassLast

@[expose] public section

noncomputable section
namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric
set_option maxHeartbeats 580000

theorem deep_le_limit (hz : 0 < (z:ℝ)-(b:ℝ)) :
    (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ)+(sharedBonus:ℝ)+(lateEightBonus:ℝ)+(lateEightFarBonus:ℝ)+(deepSixBonus:ℝ)+(lastBonus:ℝ) ≤
      MeasureScout.Density.c*(lateEightFarCoefficient+deepSixCoefficient+lastCoefficient) := by
  rw [mul_add MeasureScout.Density.c,mul_add MeasureScout.Density.c]
  exact add_le_add (add_le_add (lateEightFar_le_limit hz) deepSix_le_limit) last_le_limit

theorem weighted_deep_lim (hz : 0 < (z:ℝ)-(b:ℝ)) (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n,primaryAtom d*(lateEightFarWeight n d+deepSixWeight n d+lastWeight n d))/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*(lateEightFarCoefficient+deepSixCoefficient+lastCoefficient))) := by
  simp only [mul_add, sum_add_distrib,add_div]
  exact ((weighted_lateEightFar_lim hz D).add (weighted_deepSix_lim D)).add (weighted_last_lim D)

theorem deep_prior_from_counts (hz : 0 < (z:ℝ) - (b:ℝ)) (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, (lateEightFarWeight n d+deepSixWeight n d+lastWeight n d)-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ)+(sharedBonus:ℝ)+(lateEightBonus:ℝ)+(lateEightFarBonus:ℝ)+(deepSixBonus:ℝ)+(lastBonus:ℝ)-ε ≤
        (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_deep_lim hz D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ)+(sharedBonus:ℝ)+(lateEightBonus:ℝ)+(lateEightFarBonus:ℝ)+(deepSixBonus:ℝ)+(lastBonus:ℝ)-ε <
      MeasureScout.Density.c*(lateEightFarCoefficient+deepSixCoefficient+lastCoefficient) :=
    lt_of_lt_of_le (sub_lt_self _ hε) (deep_le_limit hz)
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*(lateEightFarWeight n d+deepSixWeight n d+lastWeight n d))/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*(lateEightFarWeight n d+deepSixWeight n d+lastWeight n d)) -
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
