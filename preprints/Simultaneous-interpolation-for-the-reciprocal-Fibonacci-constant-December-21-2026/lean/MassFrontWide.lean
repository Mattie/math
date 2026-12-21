module

public import MassEndWide

@[expose] public section

noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric

def frontTwoWeight (n d : ℕ) := endOneWeight n d + (1)*rankRamp ((z:ℝ)-(b:ℝ)) (6) n d + rankRamp ((z:ℝ)-(b:ℝ)) 3 n d
def frontTwoCoefficient : ℝ := endOneCoefficient + (15)*((z:ℝ)-(b:ℝ))^3

theorem frontTwo_le_limit (hz : 0 < (z:ℝ) - (b:ℝ)) :
    (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ) ≤
      MeasureScout.Density.c*frontTwoCoefficient := by
  have hs : (frontTwoBonus:ℝ) = (FibonacciMass.rho:ℝ)*((15)*((z:ℝ)-(b:ℝ))^3) := by
    unfold frontTwoBonus FibonacciMass.rho
    push_cast
    ring
  rw [hs,frontTwoCoefficient,mul_add]
  exact add_le_add endOne_le_limit
    (mul_le_mul_of_nonneg_right FibonacciMass.rho_le (mul_nonneg (by norm_num) (pow_nonneg hz.le _)))

theorem weighted_frontTwo_lim (hz : 0 < (z:ℝ) - (b:ℝ)) (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n,primaryAtom d*frontTwoWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*frontTwoCoefficient)) := by
  have h₆ := weightedRamp_lim (K:=100) (A:=(z:ℝ)-(b:ℝ)) (L:=6) hz
    (by norm_num) (by norm_num [z,b]) D
  have h₃ := weightedRamp_lim (K:=100) (A:=(z:ℝ)-(b:ℝ)) (L:=3) hz
    (by norm_num) (by norm_num [z,b]) D
  have h := ((weighted_endOne_lim D).add h₆).add h₃
  have he : MeasureScout.Density.c*endOneCoefficient +
      MeasureScout.Density.c*6^2*((z:ℝ)-(b:ℝ))^3/3 +
      MeasureScout.Density.c*3^2*((z:ℝ)-(b:ℝ))^3/3 = MeasureScout.Density.c*frontTwoCoefficient := by
    unfold frontTwoCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (∑ d ∈ ranks D n,primaryAtom d*endOneWeight n d)/(n:ℝ)^3 +
    weightedRamp ((z:ℝ)-(b:ℝ)) 6 100 D n/(n:ℝ)^3 + weightedRamp ((z:ℝ)-(b:ℝ)) 3 100 D n/(n:ℝ)^3 =
      (∑ d ∈ ranks D n,primaryAtom d*frontTwoWeight n d)/(n:ℝ)^3
  rw [← add_div,← add_div]
  congr 1
  unfold ranks weightedRamp
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by unfold frontTwoWeight; ring

theorem frontTwo_prior_from_counts (hz : 0 < (z:ℝ) - (b:ℝ)) (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, frontTwoWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)-ε ≤
        (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_frontTwo_lim hz D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)-ε <
      MeasureScout.Density.c*frontTwoCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) (frontTwo_le_limit hz)
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*frontTwoWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*frontTwoWeight n d) -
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
