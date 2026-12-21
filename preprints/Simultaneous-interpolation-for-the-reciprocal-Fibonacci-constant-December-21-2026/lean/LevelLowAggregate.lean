module

public import LevelLow

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology

theorem low_reorder (n : ℕ) (t : RootIndex n → ℕ) :
    ((∑ j ∈ range (n+1), tax n j)+(∑ j ∈ range (jetLength n), fee n j)-
      (∑ i ∈ band n false, loss n (radialFloor i) (t i))) =
      ∑ y ∈ range n, ((∑ j ∈ range (n+1), ramp (bLevel n y-(j:ℝ)))+
        (∑ j ∈ range (jetLength n), ramp ((j:ℝ)-iLevel n y))-
        (∑ i ∈ active n y, min (t i:ℝ) (iLevel n y))) := by
  rw [sum_sub_distrib,sum_add_distrib]
  unfold tax fee loss ramp active
  rw [sum_comm (s:=range (n+1)),sum_comm (s:=range (jetLength n))]
  rw [sum_lifetime (band n false) radialFloor (fun i _ => radialFloor_le i)]

theorem size_bounds {n : ℕ} (hn : 0 < n) :
    (jetLength n:ℝ) ≤ n ∧ (negCount n:ℝ) ≤ 130*(n:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by exact_mod_cast jetLength_le n, by linarith [negCount_bound n]⟩

theorem bLevel_size {n : ℕ} (hn : 0 < n) (y : ℕ) : bLevel n y ≤ 66*(n:ℝ) := by
  have h := size_bounds hn
  have hh : 0 ≤ negK*(y:ℝ) := mul_nonneg (by norm_num [negK]) (Nat.cast_nonneg _)
  unfold bLevel
  apply max_le <;> linarith [Nat.cast_nonneg (α:=ℝ) n,h.1,h.2]

theorem bLevel_square_sum_le (n : ℕ) :
    (∑ y ∈ range n, bLevel n y^2) ≤
      ((jetLength n:ℝ)+negCount n)^3/(12*negK) + ((jetLength n:ℝ)+negCount n)^2/4 := by
  let A := (jetLength n:ℝ)+negCount n
  have hA : 0 ≤ A := by unfold A; positivity
  have hk : 0 < negK := by norm_num [negK]
  have h := (ramp_square_sum n A negK hk).2
  rw [ramp_of_nonneg hA] at h
  have hR := ramp_nonneg (A-negK*(n:ℝ))
  have hE : 0 ≤ ramp (A-negK*(n:ℝ))^3/(3*negK) := by positivity
  have hsum := h.trans (show _ ≤ A^3/(3*negK)+A^2 by
    rw [sub_div]
    linarith [sq_nonneg (ramp (A-negK*(n:ℝ)))])
  simp_rw [bLevel_as_ramp]
  change ∑ y ∈ range n, (ramp (A-negK*(y:ℝ))/2)^2 ≤ _
  simp_rw [div_pow]
  rw [← sum_div]
  calc
    _ ≤ (A^3/(3*negK)+A^2)/(2:ℝ)^2 := div_le_div_of_nonneg_right hsum (by norm_num)
    _ = _ := by unfold A; ring

theorem low_level_point {n : ℕ} (hn0 : 0 < n)
    (hn : bLevel n ⌊(FibonacciSpacing.Numeric.c:ℝ)*(n:ℝ)⌋₊ = 0)
    (y : ℕ) (t : RootIndex n → ℕ)
    (hJ : ∀ i ∈ band n false, t i < negCap n (radialFloor i) → jetLength n ≤ t i)
    (hDistinct : ∀ i ∈ band n false, ∀ k ∈ band n false,
      t i=t k → t i < negCap n (radialFloor i) → t k < negCap n (radialFloor k) → i=k) :
    ((∑ j ∈ range (n+1), ramp (bLevel n y-(j:ℝ)))+
        (∑ j ∈ range (jetLength n), ramp ((j:ℝ)-iLevel n y))-
        (∑ i ∈ active n y, min (t i:ℝ) (iLevel n y))) ≤
        bLevel n y^2-(jetLength n:ℝ)*(activeCount n y:ℝ)-(activeCount n y:ℝ)^2/2+
          20000*(n:ℝ) := by
  have hTax := ramp_sum_le (n+1) (bLevel n y)
  rw [ramp_of_nonneg (bLevel_nonneg n y)] at hTax
  unfold rampPrimitive at hTax
  have hFee := active_fee_loss n y t hJ hDistinct
  have hRamp := pow_le_pow_left₀ (ramp_nonneg ((jetLength n:ℝ)+activeCount n y-iLevel n y))
    (active_residual_upper hn y) 2
  have hD : (activeCount n y:ℝ) ≤ negCount n := by exact_mod_cast active_count_le n y
  have hB := size_bounds hn0
  have hbl := bLevel_size hn0 y
  have hnl : (1:ℝ) ≤ n := by exact_mod_cast hn0
  nlinarith only [hTax,hFee,hRamp,hD,hB.1,hB.2,hbl,hnl]

theorem negative_low_aggregate :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t : RootIndex n → ℕ,
      (∀ i ∈ band n false, t i < negCap n (radialFloor i) → jetLength n ≤ t i) →
      (∀ i ∈ band n false, ∀ k ∈ band n false,
        t i=t k → t i < negCap n (radialFloor i) → t k < negCap n (radialFloor k) → i=k) →
      (∑ j ∈ range (n+1), tax n j)+(∑ j ∈ range (jetLength n), fee n j)-
        (∑ i ∈ band n false, loss n (radialFloor i) (t i)) ≤
        ((jetLength n:ℝ)+negCount n)^3/(12*negK) -
          (jetLength n:ℝ)*(∑ i ∈ band n false, radial i) -
          (∑ i ∈ band n false, ∑ k ∈ band n false, min (radial i) (radial k))/2 + C*(n:ℝ)^2 := by
  refine ⟨40000,?_⟩
  filter_upwards [eventually_b_end,eventually_gt_atTop (0:ℕ)] with n hn hn0 t hJ hDistinct
  rw [low_reorder]
  have hs := sum_le_sum (s:=range n) (fun y _ => low_level_point hn0 hn y t hJ hDistinct)
  have hh :
      (∑ i ∈ range n,
        (bLevel n i^2-(jetLength n:ℝ)*(activeCount n i:ℝ)-(activeCount n i:ℝ)^2/2+20000*(n:ℝ))) =
      (∑ i ∈ range n,bLevel n i^2) -
        (jetLength n:ℝ)*(∑ i ∈ band n false, (radialFloor i:ℝ)) -
        (∑ i ∈ band n false, ∑ k ∈ band n false, min (radialFloor i:ℝ) (radialFloor k:ℝ))/2+
        20000*(n:ℝ)^2 := by
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← sum_div,
      active_count_sum,active_count_square,sum_const,nsmul_eq_mul,card_range]
    ring
  rw [hh] at hs
  have hB := size_bounds hn0
  have hJ0 : 0 ≤ (jetLength n:ℝ) := Nat.cast_nonneg _
  have hN0 : 0 ≤ (negCount n:ℝ) := Nat.cast_nonneg _
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hb := bLevel_square_sum_le n
  have hScale := pow_le_pow_left₀ (add_nonneg hJ0 hN0)
    (show (jetLength n:ℝ)+negCount n ≤ 131*(n:ℝ) by linarith [hB.1,hB.2]) 2
  have hLinear := mul_le_mul_of_nonneg_left (linear_rounding n) hJ0
  have hPair := pair_rounding n
  have hProd : (jetLength n:ℝ)*(negCount n:ℝ) ≤ 130*(n:ℝ)^2 := by
    have h := mul_le_mul hB.1 hB.2 hN0 hn'
    nlinarith only [h]
  have hNSq := pow_le_pow_left₀ hN0 hB.2 2
  linarith only [hs,hb,hScale,hLinear,hPair,hProd,hNSq,sq_nonneg (n:ℝ)]

end FibFrame.Gates
