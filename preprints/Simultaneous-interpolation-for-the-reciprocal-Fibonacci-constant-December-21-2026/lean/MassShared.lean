module

public import MassWide

@[expose] public section

noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric
set_option maxHeartbeats 4000000

def sharedWeight (n d : ℕ) := wideWeight n d + (1/2:ℝ)*
    (rankRamp ((e:ℝ)+u) 3 n d-rankRamp u 8 n d)
def sharedCoefficient : ℝ := wideCoefficient + ((3/2)*((e:ℝ)+u)^3-(32/3)*(u:ℝ)^3)

theorem shared_le_limit (hz : 0 < (z:ℝ)-(b:ℝ)) :
    (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ)+(sharedBonus:ℝ) ≤
      MeasureScout.Density.c*sharedCoefficient := by
  have hs : (sharedBonus:ℝ) = (FibonacciMass.rho:ℝ)*((3/2)*((e:ℝ)+u)^3-(32/3)*(u:ℝ)^3) := by
    unfold sharedBonus FibonacciMass.rho
    push_cast
    ring
  rw [hs,sharedCoefficient,mul_add MeasureScout.Density.c]
  refine add_le_add (wide_le_limit hz) (mul_le_mul_of_nonneg_right FibonacciMass.rho_le ?_)
  norm_num [e,u]

theorem weighted_shared_lim (hz : 0 < (z:ℝ)-(b:ℝ)) (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n,primaryAtom d*sharedWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*sharedCoefficient)) := by
  have h₀ := weighted_wide_lim hz D
  have h₁ := weightedRamp_lim (K:=100) (A:=(e:ℝ)+(u:ℝ)) (L:=3)
    (by norm_num [e,u]) (by norm_num) (by norm_num [e,u]) D
  have h₂ := weightedRamp_lim (K:=100) (A:=(u:ℝ)) (L:=8)
    (by norm_num [u]) (by norm_num) (by norm_num [u]) D
  have h := h₀.add ((h₁.sub h₂).const_mul (1/2:ℝ))
  have he : MeasureScout.Density.c*wideCoefficient +
      (1/2:ℝ)*(MeasureScout.Density.c*3^2*((e:ℝ)+u)^3/3 -
        MeasureScout.Density.c*8^2*(u:ℝ)^3/3) = MeasureScout.Density.c*sharedCoefficient := by
    unfold sharedCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [← sub_div,← mul_div_assoc,← add_div]
  congr 1
  unfold ranks weightedRamp
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by unfold sharedWeight; ring

theorem shared_prior_from_counts (hz : 0 < (z:ℝ) - (b:ℝ)) (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, sharedWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ)+(sharedBonus:ℝ)-ε ≤
        (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_shared_lim hz D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ)+(sharedBonus:ℝ)-ε <
      MeasureScout.Density.c*sharedCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) (shared_le_limit hz)
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*sharedWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*sharedWeight n d) -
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
