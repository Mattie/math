module

public import MassExterior

@[expose] public section

/- Integral phases at the reverse 8-gate of layer six. -/
noncomputable section
namespace FibonacciSpacing.Numeric
def reverseBonus : ℚ := (3/9.86960440109)*32*c^3
end FibonacciSpacing.Numeric

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric

def extendedWeight (n d : ℕ) := exteriorWeight n d + (3/2:ℝ)*rankRamp c 8 n d
def extendedCoefficient : ℝ := exteriorCoefficient + 32*(c:ℝ)^3

theorem extended_le_limit :
    (prior:ℝ)+(supplement:ℝ)+(reverseBonus:ℝ) ≤ MeasureScout.Density.c*extendedCoefficient := by
  have hs : (reverseBonus:ℝ) = (FibonacciMass.rho:ℝ)*(32*(c:ℝ)^3) := by
    unfold reverseBonus FibonacciMass.rho
    push_cast
    ring
  rw [hs,extendedCoefficient,mul_add]
  exact add_le_add exterior_le_limit
    (mul_le_mul_of_nonneg_right FibonacciMass.rho_le (by norm_num [c]))

theorem weighted_extended_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n, primaryAtom d*extendedWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*extendedCoefficient)) := by
  have h₄ := weightedRamp_lim (K:=100) (A:=(c:ℝ)) (L:=8) (by norm_num [c]) (by norm_num) (by norm_num [c]) D
  have h := (weighted_exterior_lim D).add (h₄.const_mul (3/2:ℝ))
  have he : MeasureScout.Density.c*exteriorCoefficient +
      (3/2:ℝ)*(MeasureScout.Density.c*8^2*(c:ℝ)^3/3) = MeasureScout.Density.c*extendedCoefficient := by
    unfold extendedCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (∑ d ∈ ranks D n,primaryAtom d*exteriorWeight n d)/(n:ℝ)^3 +
    (3/2:ℝ)*(weightedRamp (c:ℝ) 8 100 D n/(n:ℝ)^3) =
      (∑ d ∈ ranks D n,primaryAtom d*extendedWeight n d)/(n:ℝ)^3
  rw [← mul_div_assoc,← add_div]
  congr 1
  unfold ranks weightedRamp
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by unfold extendedWeight; ring

theorem extended_prior_lower (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, extendedWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(reverseBonus:ℝ)-ε ≤ (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_extended_lim D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)+(reverseBonus:ℝ)-ε < MeasureScout.Density.c*extendedCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) extended_le_limit
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*extendedWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*extendedWeight n d) -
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

theorem extended_prior_from_counts (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ Ioc D (100*n),
        6*max 0 ((n:ℝ)*A₁-(d:ℝ)/12)+(1/2:ℝ)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24)+
          2*max 0 ((n:ℝ)*A₃-(d:ℝ)/8)+4*max 0 ((n:ℝ)*A₄-(d:ℝ)/24)+
          (3/2:ℝ)*max 0 ((n:ℝ)*(c:ℝ)-(d:ℝ)/8)-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(reverseBonus:ℝ)-ε ≤
        (∑ d ∈ Ioc D (100*n), primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 :=
  extended_prior_lower D C hε

end FibonacciMassCross
