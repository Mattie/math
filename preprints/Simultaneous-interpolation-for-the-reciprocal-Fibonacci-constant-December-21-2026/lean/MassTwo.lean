module

public import MassMiddle

@[expose] public section

/- The additional power on the translated first negative crossing.
The smaller of its two upper endpoints gives a difference of ramps. -/
noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric

def A₆ : ℝ := ((c+u:ℚ):ℝ)
def twoWeight (n d : ℕ) := middleWeight n d + 2*rankRamp A₆ 4 n d - 2*rankRamp u 8 n d
def twoCoefficient : ℝ := middleCoefficient + ((32/3)*A₆^3 - (128/3)*(u:ℝ)^3)

theorem two_le_limit :
    (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ) ≤ MeasureScout.Density.c*twoCoefficient := by
  have hs : (twoBonus:ℝ) = (FibonacciMass.rho:ℝ)*((32/3)*A₆^3 - (128/3)*(u:ℝ)^3) := by
    unfold twoBonus A₆ FibonacciMass.rho
    push_cast
    ring
  rw [hs,twoCoefficient,mul_add]
  exact add_le_add middle_le_limit
    (mul_le_mul_of_nonneg_right FibonacciMass.rho_le (by norm_num [A₆,c,u]))

theorem weighted_two_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n, primaryAtom d*twoWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*twoCoefficient)) := by
  have h₇ := weightedRamp_lim (K:=100) (A:=A₆) (L:=4) (by norm_num [A₆,c,u])
    (by norm_num) (by norm_num [A₆,c,u]) D
  have h₈ := weightedRamp_lim (K:=100) (A:=(u:ℝ)) (L:=8) (by norm_num [u])
    (by norm_num) (by norm_num [u]) D
  have h := ((weighted_middle_lim D).add (h₇.const_mul (2:ℝ))).sub (h₈.const_mul (2:ℝ))
  have he : MeasureScout.Density.c*middleCoefficient +
      (2:ℝ)*(MeasureScout.Density.c*4^2*A₆^3/3) -
      (2:ℝ)*(MeasureScout.Density.c*8^2*(u:ℝ)^3/3) = MeasureScout.Density.c*twoCoefficient := by
    unfold twoCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (∑ d ∈ ranks D n,primaryAtom d*middleWeight n d)/(n:ℝ)^3 +
    (2:ℝ)*(weightedRamp A₆ 4 100 D n/(n:ℝ)^3) -
    (2:ℝ)*(weightedRamp (u:ℝ) 8 100 D n/(n:ℝ)^3) =
      (∑ d ∈ ranks D n,primaryAtom d*twoWeight n d)/(n:ℝ)^3
  rw [← mul_div_assoc,← add_div,← mul_div_assoc,← sub_div]
  congr 1
  unfold ranks weightedRamp
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by unfold twoWeight; ring

theorem two_prior_lower (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, twoWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)-ε ≤
        (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_two_lim D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)-ε <
      MeasureScout.Density.c*twoCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) two_le_limit
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*twoWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*twoWeight n d) -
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

theorem two_prior_from_counts (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ Ioc D (100*n),
        6*max 0 ((n:ℝ)*A₁-(d:ℝ)/12)+(1/2:ℝ)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24)+
          2*max 0 ((n:ℝ)*A₃-(d:ℝ)/8)+4*max 0 ((n:ℝ)*A₄-(d:ℝ)/24)+
          (3/2:ℝ)*max 0 ((n:ℝ)*A₅-(d:ℝ)/8)-(3/2:ℝ)*max 0 ((n:ℝ)*(a:ℝ)-(d:ℝ)/24)+
          2*max 0 ((n:ℝ)*A₆-(d:ℝ)/4)-2*max 0 ((n:ℝ)*(u:ℝ)-(d:ℝ)/8)-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)-ε ≤
        (∑ d ∈ Ioc D (100*n), primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 :=
  two_prior_lower D C hε

end FibonacciMassCross
