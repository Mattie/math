module

public import MassSixTail

@[expose] public section

noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric

def deepSixWeight (n d : ℕ) := (1/2:ℝ)*rankRamp e (24/13) n d

def deepSixCoefficient : ℝ := (96/169)*(e:ℝ)^3

theorem deepSix_le_limit : (deepSixBonus:ℝ) ≤ MeasureScout.Density.c*deepSixCoefficient := by
  have hB : (deepSixBonus:ℝ) = (FibonacciMass.rho:ℝ)*deepSixCoefficient := by
    unfold deepSixBonus FibonacciMass.rho deepSixCoefficient
    push_cast
    ring
  rw [hB]
  exact mul_le_mul_of_nonneg_right FibonacciMass.rho_le (by unfold deepSixCoefficient; norm_num [e])

theorem weighted_deepSix_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n, primaryAtom d*deepSixWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*deepSixCoefficient)) := by
  have h := (weightedRamp_lim (K:=100) (A:=(e:ℝ)) (L:=24/13)
    (by norm_num [e]) (by norm_num) (by norm_num [e]) D).const_mul (1/2:ℝ)
  have he : (1/2:ℝ)*(MeasureScout.Density.c*(24/13)^2*(e:ℝ)^3/3) =
      MeasureScout.Density.c*deepSixCoefficient := by unfold deepSixCoefficient; ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [← mul_div_assoc]
  congr 1
  unfold ranks weightedRamp
  rw [mul_sum]
  exact sum_congr rfl (fun d _ => by unfold deepSixWeight; ring)

theorem deepSix_prior_from_counts (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, deepSixWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (deepSixBonus:ℝ)-ε ≤
        (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_deepSix_lim D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (deepSixBonus:ℝ)-ε <
      MeasureScout.Density.c*deepSixCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) deepSix_le_limit
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*deepSixWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*deepSixWeight n d) -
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
