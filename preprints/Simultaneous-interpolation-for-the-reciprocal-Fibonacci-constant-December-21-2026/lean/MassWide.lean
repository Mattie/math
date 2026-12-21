module

public import MassFrontWide
public import MassResidue

@[expose] public section

noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric
set_option maxHeartbeats 4000000

def wideWeight (n d : ℕ) := frontTwoWeight n d + rankRamp v (3/2) n d +
    (if d%2=0 then rankRamp ((z:ℝ)-i) 6 n d-rankRamp ((z:ℝ)-b) 6 n d else 0) +
    (if d%4=2 then (1/2:ℝ)*(rankRamp ((z:ℝ)-a) 8 n d-rankRamp ((z:ℝ)-i) 6 n d) else 0)
def wideCoefficient : ℝ := frontTwoCoefficient + ((3/4)*(v:ℝ)^3+4*(((z:ℝ)-(i:ℝ))^3-((z:ℝ)-(b:ℝ))^3)+((16/9)*((z:ℝ)-(a:ℝ))^3-((z:ℝ)-(i:ℝ))^3))

theorem wide_le_limit (hz : 0 < (z:ℝ)-(b:ℝ)) :
    (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ) ≤
      MeasureScout.Density.c*wideCoefficient := by
  have hs : (wideBonus:ℝ) = (FibonacciMass.rho:ℝ)*((3/4)*(v:ℝ)^3+4*(((z:ℝ)-(i:ℝ))^3-((z:ℝ)-(b:ℝ))^3)+((16/9)*((z:ℝ)-(a:ℝ))^3-((z:ℝ)-(i:ℝ))^3)) := by
    unfold wideBonus FibonacciMass.rho
    push_cast
    ring
  rw [hs,wideCoefficient,mul_add MeasureScout.Density.c]
  refine add_le_add (frontTwo_le_limit hz) (mul_le_mul_of_nonneg_right FibonacciMass.rho_le ?_)
  have ha : (a:ℝ) ≤ (i:ℝ) := by norm_num [a,i]
  have hi : (i:ℝ) ≤ (b:ℝ) := by norm_num [i,b]
  have hv : 0 ≤ (v:ℝ) := by norm_num [v]
  have hb : 0 ≤ (z:ℝ) - i := hz.le.trans (sub_le_sub_left hi _)
  have h₁ := pow_le_pow_left₀ hz.le (sub_le_sub_left hi (z:ℝ)) 3
  have h₂ := pow_le_pow_left₀ hb (sub_le_sub_left ha (z:ℝ)) 3
  linarith only [h₁,h₂,pow_nonneg hv 3,pow_nonneg hb 3]

theorem weighted_wide_lim (hz : 0 < (z:ℝ)-(b:ℝ)) (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n,primaryAtom d*wideWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*wideCoefficient)) := by
  have h₀ := weighted_frontTwo_lim hz D
  have h₁ := weightedRamp_lim (K:=100) (A:=(v:ℝ)) (L:=3/2) (by norm_num [v]) (by norm_num)
    (by norm_num [v]) D
  have hi : 0 < (z:ℝ)-i := hz.trans_le (sub_le_sub_left (by norm_num [i,b]) _)
  have ha : 0 < (z:ℝ)-a := hi.trans_le (sub_le_sub_left (by norm_num [a,i]) _)
  have h₂ := Residue.weightedRamp_lim (fun d => d%2=0) Residue.primary_even_asymp
    (K:=100) (L:=6) hi (by norm_num) (by norm_num [z,i]) D
  have h₃ := Residue.weightedRamp_lim (fun d => d%2=0) Residue.primary_even_asymp
    (K:=100) (L:=6) hz (by norm_num) (by norm_num [z,b]) D
  have h₄ := Residue.weightedRamp_lim (fun d => d%4=2) primary_two_mod_four_asymp
    (K:=100) (L:=8) ha (by norm_num) (by norm_num [z,a]) D
  have h₅ := Residue.weightedRamp_lim (fun d => d%4=2) primary_two_mod_four_asymp
    (K:=100) (L:=6) hi (by norm_num) (by norm_num [z,i]) D
  have h := ((h₀.add h₁).add (h₂.sub h₃)).add ((h₄.sub h₅).const_mul (1/2:ℝ))
  have he : MeasureScout.Density.c*frontTwoCoefficient +
      MeasureScout.Density.c*(3/2)^2*(v:ℝ)^3/3 +
      (MeasureScout.Density.c/3*6^2*((z:ℝ)-i)^3/3 - MeasureScout.Density.c/3*6^2*((z:ℝ)-b)^3/3) +
      (1/2:ℝ)*(MeasureScout.Density.c/6*8^2*((z:ℝ)-a)^3/3 - MeasureScout.Density.c/6*6^2*((z:ℝ)-i)^3/3) =
      MeasureScout.Density.c*wideCoefficient := by
    unfold wideCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [← sub_div,← mul_div_assoc,← add_div]
  congr 1
  unfold ranks weightedRamp Residue.weighted
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  simp only [Residue.atom,wideWeight]
  split_ifs <;> ring

theorem wide_prior_from_counts (hz : 0 < (z:ℝ) - (b:ℝ)) (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, wideWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ)-ε ≤
        (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_wide_lim hz D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)+(twoBonus:ℝ)+(oddBonus:ℝ)+(thirdBonus:ℝ)+(sixTailBonus:ℝ)+(eightTailBonus:ℝ)+(endOneBonus:ℝ)+(frontTwoBonus:ℝ)+(wideBonus:ℝ)-ε <
      MeasureScout.Density.c*wideCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) (wide_le_limit hz)
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*wideWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*wideWeight n d) -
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
