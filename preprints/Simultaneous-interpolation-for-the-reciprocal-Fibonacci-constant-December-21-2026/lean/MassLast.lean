module

public import MassCross

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric

def lastSecondWeight (n d : ℕ) := (1/2:ℝ)*rankRamp v (3/2) n d
def lastDeepWeight (n d : ℕ) := (2:ℝ)*rankRamp v (8/7) n d
def lastWeight (n d : ℕ) := lastSecondWeight n d+lastDeepWeight n d

def lastSecondCoefficient : ℝ := (3/8)*(v:ℝ)^3
def lastDeepCoefficient : ℝ := (128/147)*(v:ℝ)^3
def lastCoefficient : ℝ := lastSecondCoefficient+lastDeepCoefficient

theorem last_le_limit : (lastBonus:ℝ) ≤ MeasureScout.Density.c*lastCoefficient := by
  have hB : (lastBonus:ℝ) = (FibonacciMass.rho:ℝ)*lastCoefficient := by
    unfold lastBonus lastSecondBonus lastDeepBonus FibonacciMass.rho lastCoefficient
      lastSecondCoefficient lastDeepCoefficient
    push_cast
    ring
  rw [hB]
  exact mul_le_mul_of_nonneg_right FibonacciMass.rho_le
    (by unfold lastCoefficient lastSecondCoefficient lastDeepCoefficient; norm_num [v])

private theorem weighted_last_component_lim (k L : ℝ) (hL : 0<L) (hRoom : L*(v:ℝ)≤100) (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n, primaryAtom d*(k*rankRamp v L n d))/(n:ℝ)^3)
      atTop (𝓝 (k*(MeasureScout.Density.c*L^2*(v:ℝ)^3/3))) := by
  have h := (weightedRamp_lim (K:=100) (A:=(v:ℝ)) (L:=L) (by norm_num [v]) hL hRoom D).const_mul k
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [← mul_div_assoc]
  congr 1
  unfold ranks weightedRamp
  rw [mul_sum]
  exact sum_congr rfl (fun d _ => by ring)

theorem weighted_lastSecond_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n,primaryAtom d*lastSecondWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*lastSecondCoefficient)) := by
  have h := weighted_last_component_lim (1/2) (3/2) (by norm_num) (by norm_num [v]) D
  have he : (1/2:ℝ)*(MeasureScout.Density.c*(3/2)^2*(v:ℝ)^3/3) =
      MeasureScout.Density.c*lastSecondCoefficient := by unfold lastSecondCoefficient; ring
  rwa [he] at h

theorem weighted_lastDeep_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n,primaryAtom d*lastDeepWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*lastDeepCoefficient)) := by
  have h := weighted_last_component_lim 2 (8/7) (by norm_num) (by norm_num [v]) D
  have he : (2:ℝ)*(MeasureScout.Density.c*(8/7)^2*(v:ℝ)^3/3) =
      MeasureScout.Density.c*lastDeepCoefficient := by unfold lastDeepCoefficient; ring
  rwa [he] at h

theorem weighted_last_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n,primaryAtom d*lastWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*lastCoefficient)) := by
  have h := (weighted_lastSecond_lim D).add (weighted_lastDeep_lim D)
  rw [← mul_add,show lastSecondCoefficient+lastDeepCoefficient=lastCoefficient from rfl] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [← add_div]
  congr 1
  rw [← sum_add_distrib]
  exact sum_congr rfl fun d _ => by unfold lastWeight; ring

theorem last_prior_from_counts (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, lastWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (lastBonus:ℝ)-ε ≤
        (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_last_lim D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (lastBonus:ℝ)-ε <
      MeasureScout.Density.c*lastCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) last_le_limit
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*lastWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*lastWeight n d) -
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
