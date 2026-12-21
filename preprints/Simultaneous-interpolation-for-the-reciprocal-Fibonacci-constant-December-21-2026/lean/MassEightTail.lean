module

public import MassSixTail

@[expose] public section

noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric

def eightTailWeight (n d : ℕ) := sixTailWeight n d + (1)*rankRamp c (8/3) n d
def eightTailCoefficient : ℝ := sixTailCoefficient + (64/27)*(c:ℝ)^3

theorem eightTail_le_limit :
    (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ) ≤
      MeasureScout.Density.c*eightTailCoefficient := by
  have hs : (eightTailBonus:ℝ) = (FibonacciMass.rho:ℝ)*((64/27)*(c:ℝ)^3) := by
    unfold eightTailBonus FibonacciMass.rho
    push_cast
    ring
  rw [hs,eightTailCoefficient,mul_add]
  exact add_le_add sixTail_le_limit
    (mul_le_mul_of_nonneg_right FibonacciMass.rho_le (by norm_num [c]))

theorem weighted_eightTail_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n,primaryAtom d*eightTailWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*eightTailCoefficient)) := by
  have h₉ := weightedRamp_lim (K:=100) (A:=(c:ℝ)) (L:=8/3) (by norm_num [c])
    (by norm_num) (by norm_num [c]) D
  have h := (weighted_sixTail_lim D).add (h₉.const_mul (1:ℝ))
  have he : MeasureScout.Density.c*sixTailCoefficient +
      (1:ℝ)*(MeasureScout.Density.c*(8/3)^2*(c:ℝ)^3/3) = MeasureScout.Density.c*eightTailCoefficient := by
    unfold eightTailCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (∑ d ∈ ranks D n,primaryAtom d*sixTailWeight n d)/(n:ℝ)^3 +
    (1:ℝ)*(weightedRamp c (8/3) 100 D n/(n:ℝ)^3) =
      (∑ d ∈ ranks D n,primaryAtom d*eightTailWeight n d)/(n:ℝ)^3
  rw [← mul_div_assoc,← add_div]
  congr 1
  unfold ranks weightedRamp
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by unfold eightTailWeight; ring

theorem eightTail_prior_from_counts (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, eightTailWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)-ε ≤
        (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_eightTail_lim D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)-ε <
      MeasureScout.Density.c*eightTailCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) eightTail_le_limit
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*eightTailWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*eightTailWeight n d) -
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
