module

public import MassThird

@[expose] public section

noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric

def sixTailWeight (n d : ℕ) := thirdWeight n d + (1/2)*rankRamp e (24/7) n d
def sixTailCoefficient : ℝ := thirdCoefficient + (96/49)*(e:ℝ)^3

theorem sixTail_le_limit :
    (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ) ≤
      MeasureScout.Density.c*sixTailCoefficient := by
  have hs : (sixTailBonus:ℝ) = (FibonacciMass.rho:ℝ)*((96/49)*(e:ℝ)^3) := by
    unfold sixTailBonus FibonacciMass.rho
    push_cast
    ring
  rw [hs,sixTailCoefficient,mul_add]
  exact add_le_add third_le_limit
    (mul_le_mul_of_nonneg_right FibonacciMass.rho_le (by norm_num [e]))

theorem weighted_sixTail_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n,primaryAtom d*sixTailWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*sixTailCoefficient)) := by
  have h₉ := weightedRamp_lim (K:=100) (A:=(e:ℝ)) (L:=24/7) (by norm_num [e])
    (by norm_num) (by norm_num [e]) D
  have h := (weighted_third_lim D).add (h₉.const_mul (1/2:ℝ))
  have he : MeasureScout.Density.c*thirdCoefficient +
      (1/2:ℝ)*(MeasureScout.Density.c*(24/7)^2*(e:ℝ)^3/3) = MeasureScout.Density.c*sixTailCoefficient := by
    unfold sixTailCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (∑ d ∈ ranks D n,primaryAtom d*thirdWeight n d)/(n:ℝ)^3 +
    (1/2:ℝ)*(weightedRamp e (24/7) 100 D n/(n:ℝ)^3) =
      (∑ d ∈ ranks D n,primaryAtom d*sixTailWeight n d)/(n:ℝ)^3
  rw [← mul_div_assoc,← add_div]
  congr 1
  unfold ranks weightedRamp
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by unfold sixTailWeight; ring

theorem sixTail_prior_from_counts (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, sixTailWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)-ε ≤
        (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_sixTail_lim D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)-ε <
      MeasureScout.Density.c*sixTailCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) sixTail_le_limit
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*sixTailWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*sixTailWeight n d) -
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
