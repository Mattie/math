module

public import LevelCounting

@[expose] public section

open Finset FibonacciMass
open FibonacciSpacing.Numeric

namespace FibFrame.Gates

private theorem ramp_quadratic {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hxn : x ≤ a*n) :
    x^2/(2*a) ≤ ∑ y ∈ range n, max 0 (x-a*y) := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero,mul_zero] at hxn
    have : x = 0 := le_antisymm hxn hx
    simp [this]
  | succ n ih =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, sub_zero, max_eq_right hx]
    by_cases hx' : x ≤ a
    · have hsum : 0 ≤ ∑ y ∈ range n, max 0 (x-a*(↑(y+1):ℝ)) :=
        sum_nonneg fun _ _ => le_max_left _ _
      apply (div_le_iff₀ (by positivity : 0 < 2*a)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hx' hx, mul_nonneg ha.le hx, mul_nonneg ha.le hsum]
    · have hxa : 0 ≤ x-a := sub_nonneg.mpr (le_of_not_ge hx')
      have hxan : x-a ≤ a*n := by
        rw [Nat.cast_succ] at hxn
        linarith
      have hp := ih (x-a) hxa hxan
      have hdiff : x^2/(2*a)-(x-a)^2/(2*a) ≤ x := by
        rw [← sub_div]
        apply (div_le_iff₀ (by positivity : 0 < 2*a)).mpr
        nlinarith only [sq_nonneg a]
      have he : ∑ y ∈ range n, max 0 (x-a-a*y) =
          ∑ y ∈ range n, max 0 (x-a*(↑(y+1):ℝ)) := by
        apply sum_congr rfl
        intro i _
        rw [Nat.cast_succ]
        congr 1
        ring
      rw [he] at hp
      linarith

theorem bLevel_le_zero (n y : ℕ) : bLevel n y ≤ bLevel n 0 := by
  unfold bLevel
  apply max_le_max le_rfl
  have h := mul_nonneg (by norm_num [negK] : 0 ≤ negK) (Nat.cast_nonneg y : 0 ≤ (y:ℝ))
  simp only [Nat.cast_zero,mul_zero,sub_zero]
  linarith

theorem level_ramp_le (n y : ℕ) {t j : ℝ} (hjt : j ≤ t) :
    max 0 (t-j-(389/2:ℝ)*y) ≤
      max 0 (t-iLevel n y)+max 0 (bLevel n y-j)-max 0 (j-bLevel n 0-(389/2:ℝ)*y) := by
  have hB := bLevel_le_zero n y
  unfold iLevel
  by_cases h : j-bLevel n 0-(389/2:ℝ)*y ≤ 0
  · rw [max_eq_left h,sub_zero]
    exact max_le (add_nonneg (le_max_left ..) (le_max_left ..)) (by
      have h₁ : t-(bLevel n y+389/2*y) ≤ max 0 (t-(bLevel n y+389/2*y)) := le_max_right ..
      have h₂ : bLevel n y-j ≤ max 0 (bLevel n y-j) := le_max_right ..
      linarith)
  · rw [max_eq_right (le_of_not_ge h)]
    have h₁ : t-(bLevel n y+389/2*y) ≤ max 0 (t-(bLevel n y+389/2*y)) := le_max_right ..
    have h₂ : 0 ≤ max 0 (bLevel n y-j) := le_max_left ..
    have hy : 0 ≤ (389/2:ℝ)*y := by positivity
    exact max_le (by linarith) (by linarith)

theorem divergent_level_bound {n t j : ℕ} (hjt : j ≤ t)
    (ht : (t:ℝ)-j ≤ (389/2:ℝ)*n) :
    ((t:ℝ)-j)^2/389 ≤ fee n t+tax n j-highGain n n j := by
  have h := ramp_quadratic (by norm_num : 0 < (389/2:ℝ)) n ((t:ℝ)-j)
    (sub_nonneg.mpr (Nat.cast_le.mpr hjt)) ht
  norm_num at h
  refine h.trans ?_
  unfold fee tax highGain
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun y _ => level_ramp_le n y (Nat.cast_le.mpr hjt)

theorem fee_sub_depth (n v t : ℕ) (hvn : v ≤ n) (ht : t ≤ negCap n v) :
    fee n t-(v:ℝ)*t ≤ -loss n v t+ if t = negCap n v then (n:ℝ) else 0 := by
  have hbase :
      (∑ y ∈ range v, max 0 ((t:ℝ)-iLevel n y)) = (v:ℝ)*t-loss n v t := by
    rw [loss, ← show ∑ _y ∈ range v, (t:ℝ) = (v:ℝ)*t by simp, ← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    by_cases h : (t:ℝ) ≤ iLevel n y
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_self]
    · rw [min_eq_right (le_of_not_ge h),max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
  have hsplit := sum_range_add (fun y => max 0 ((t:ℝ)-iLevel n y)) v (n-v)
  rw [Nat.add_sub_of_le hvn,hbase] at hsplit
  unfold fee
  rw [hsplit]
  suffices htail : (∑ y ∈ range (n-v), max 0 ((t:ℝ)-iLevel n (v+y))) ≤
      if t = negCap n v then (n:ℝ) else 0 by linarith
  split_ifs with he
  · have hceil : (negCap n v:ℝ) < iLevel n v+1 := by
      simpa only [negCap] using Nat.ceil_lt_add_one (iLevel_nonneg n v)
    calc
      _ ≤ ∑ _y ∈ range (n-v), (1:ℝ) := sum_le_sum fun y _ => max_le (by norm_num) (by
        have h := iLevel_mono n (Nat.le_add_right v y)
        have ht' : (t:ℝ) = (negCap n v:ℝ) := by exact_mod_cast he
        linarith)
      _ ≤ _ := by simp only [sum_const,card_range,nsmul_eq_mul,mul_one]; exact_mod_cast Nat.sub_le n v
  · apply sum_nonpos
    intro y _
    apply max_le le_rfl
    have ht' : (t:ℝ) < iLevel n v := Nat.lt_ceil.mp (lt_of_le_of_ne ht he)
    have h := iLevel_mono n (Nat.le_add_right v y)
    linarith

theorem loss_highGain_le (n v t j : ℕ) (hjt : t ≤ j) :
    loss n v t+highGain n v j ≤ (v:ℝ)*j := by
  rw [loss,highGain,← sum_add_distrib,← show ∑ _y ∈ range v, (j:ℝ) = (v:ℝ)*j by simp]
  apply sum_le_sum
  intro y _
  unfold iLevel
  by_cases h : (j:ℝ)-bLevel n 0-(389/2:ℝ)*y ≤ 0
  · rw [max_eq_left h,add_zero]
    exact (min_le_left ..).trans (Nat.cast_le.mpr hjt)
  · rw [max_eq_right (le_of_not_ge h)]
    have h₁ : min (t:ℝ) (bLevel n y+389/2*y) ≤ bLevel n y+389/2*y := min_le_right ..
    have h₂ := bLevel_le_zero n y
    linarith

theorem negative_radial_le_half {n : ℕ} (i : RootIndex n) (hi : i ∈ band n false) :
    radial i ≤ (n : ℝ)/2 := by
  have hm := (mem_filter.mp hi).2
  have hc : (i.1.val.1.cutoff : ℝ) ≤ (1/2:ℝ) := by
    cases h : i.1.val.1 <;> simp [h,Mode.positive] at hm <;> norm_num [h,Mode.cutoff,FibonacciSpacing.Numeric.c,FibonacciSpacing.Numeric.e,FibonacciSpacing.Numeric.v]
  refine (radius_cap i.1.property).2.trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

theorem negCap_linear_bound {n : ℕ} (hn : 100 ≤ n) (i : RootIndex n) (hi : i ∈ band n false) :
    negCap n (radialFloor i) ≤ 120*n := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hV : (radialFloor i:ℝ) ≤ (n:ℝ)/2 := (radialFloor_mem i).1.trans (negative_radial_le_half i hi)
  have hN := negCount_bound n
  have hJ : (jetLength n:ℝ) ≤ n := by exact_mod_cast jetLength_le n
  have hb : bLevel n (radialFloor i) ≤ 16*(n:ℝ) := by
    unfold bLevel negK
    have hv : 0 ≤ (radialFloor i:ℝ) := Nat.cast_nonneg _
    apply max_le (by positivity)
    norm_num
    linarith
  apply Nat.ceil_le.mpr
  unfold iLevel
  push_cast
  nlinarith only [hb, hV]

end FibFrame.Gates
