module

public import MassOdd

@[expose] public section

noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric

def thirdWeight (n d : ℕ) := oddWeight n d + 4*rankRamp c (12/11) n d
def thirdCoefficient : ℝ := oddCoefficient + (192/121)*(c:ℝ)^3

theorem third_le_limit :
    (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ) ≤
      MeasureScout.Density.c*thirdCoefficient := by
  have hs : (thirdBonus:ℝ) = (FibonacciMass.rho:ℝ)*((192/121)*(c:ℝ)^3) := by
    unfold thirdBonus FibonacciMass.rho
    push_cast
    ring
  rw [hs,thirdCoefficient,mul_add]
  exact add_le_add odd_le_limit
    (mul_le_mul_of_nonneg_right FibonacciMass.rho_le (by norm_num [c]))

theorem weighted_third_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n,primaryAtom d*thirdWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*thirdCoefficient)) := by
  have h₉ := weightedRamp_lim (K:=100) (A:=(c:ℝ)) (L:=12/11) (by norm_num [c])
    (by norm_num) (by norm_num [c]) D
  have h := (weighted_odd_lim D).add (h₉.const_mul (4:ℝ))
  have he : MeasureScout.Density.c*oddCoefficient +
      (4:ℝ)*(MeasureScout.Density.c*(12/11)^2*(c:ℝ)^3/3) = MeasureScout.Density.c*thirdCoefficient := by
    unfold thirdCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (∑ d ∈ ranks D n,primaryAtom d*oddWeight n d)/(n:ℝ)^3 +
    (4:ℝ)*(weightedRamp c (12/11) 100 D n/(n:ℝ)^3) =
      (∑ d ∈ ranks D n,primaryAtom d*thirdWeight n d)/(n:ℝ)^3
  rw [← mul_div_assoc,← add_div]
  congr 1
  unfold ranks weightedRamp
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by unfold thirdWeight; ring

theorem third_prior_from_counts (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, thirdWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)-ε ≤
        (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_third_lim D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)-ε <
      MeasureScout.Density.c*thirdCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) third_le_limit
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*thirdWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*thirdWeight n d) -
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
