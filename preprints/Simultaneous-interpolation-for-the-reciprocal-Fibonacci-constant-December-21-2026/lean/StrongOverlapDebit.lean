module

public import StrongOverlapCount
public import StrongOverlapHigh
public import LevelOverlap

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Filter Topology Finset FibonacciSpacing.Numeric

theorem overlap_quota_nonneg (n : ℕ) (z : Pick n) :
    0 ≤ strongHighQuota n (negExponent z) := by
  unfold strongHighQuota
  norm_num [negK]
  positivity

theorem strong_negative_debit :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z : Pick n,
      (strongHighQuota n (negExponent z))^3/1251-C*(n:ℝ)^2 ≤
        (∑ i ∈ divergentBand n, strongHighGain n (life n i) (negExponent z i))+
        (∑ t ∈ unusedDepths z false, overlapHoleWeight n t)+
        ∑ t ∈ unusedDepths z true, overlapHoleWeight n t := by
  obtain ⟨C,hC⟩ := negative_strong_high_aggregate
  refine ⟨C+100,?_⟩
  filter_upwards [hC,eventually_gt_atTop (0:ℕ)] with n hn hn' z
  have hh := hn (negExponent z) (negative_exponent_fiber z)
  have ho := overlap_both_holes hn' z
  have hq := pow_le_pow_left₀ (overlap_quota_nonneg n z)
    (show strongHighQuota n (negExponent z) ≤ (highCount n (negExponent z):ℝ) from min_le_left _ _) 3
  have hqp := pow_nonneg (overlap_quota_nonneg n z) 3
  norm_num [negK] at hh ho
  linarith only [hh,ho,hq,hqp]

theorem strong_cap_lim :
    Tendsto (fun n : ℕ => (389/2:ℝ)*((jetLength n:ℝ)+negCount n)/negK/(n:ℝ))
      atTop (𝓝 ((389/2:ℝ)*((j:ℝ)+(d:ℝ))/negK)) := by
  have hd : Tendsto (fun n : ℕ => (negCount n:ℝ)/(n:ℝ)) atTop (𝓝 (d:ℝ)) := by
    simpa only [negCount,Bool.false_eq_true,ite_false] using band_card_lim false
  refine (((jetLength_lim.add hd).const_mul (389/2:ℝ)).div_const negK).congr' ?_
  exact Eventually.of_forall fun n => by
    change (389/2:ℝ)*((jetLength n:ℝ)/(n:ℝ)+(negCount n:ℝ)/(n:ℝ))/negK =
      (389/2:ℝ)*((jetLength n:ℝ)+negCount n)/negK/(n:ℝ)
    ring

theorem overlap_cap_dominates : ∀ᶠ n : ℕ in atTop,
    (tailGap n:ℝ) ≤ (389/2:ℝ)*((jetLength n:ℝ)+negCount n)/negK := by
  have h := tailGap_lim.eventually_lt strong_cap_lim (by
    norm_num [h,negK,j,d,D,FibonacciSpacing.Numeric.pos,FibonacciSpacing.Numeric.neg,M,a,b,c,FibonacciSpacing.Numeric.e,u,v,z,i,l,r])
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
  exact ((div_lt_div_iff_of_pos_right (by exact_mod_cast hp : 0 < (n:ℝ))).mp hn).le

theorem strong_overlap_cubics {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3/(86.5:ℝ)^2 ≤ x^3/(35.5:ℝ)^2+y^3/(51:ℝ)^2 := by
  let t := (x+y)/86.5
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 := mul_nonneg (sq_nonneg (x/35.5-t)) (show 0 ≤ x/35.5+2*t by positivity)
  have h2 := mul_nonneg (sq_nonneg (y/51-t)) (show 0 ≤ y/51+2*t by positivity)
  unfold t at h1 h2
  norm_num at h1 h2 ⊢
  nlinarith only [h1,h2]
theorem strong_overlap_absorb (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (h:ℝ)^3/7569*(n:ℝ)^3 ≤ (tailGap n:ℝ)^3/(86.5:ℝ)^2-C*(n:ℝ)^2 := by
  have hlim := (((tailGap_lim.pow 3).div_const ((86.5:ℝ)^2)).sub
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul C))
  have hstrict : (h:ℝ)^3/7569 < (h:ℝ)^3/(86.5:ℝ)^2-C*0 := by
    have hpos := pow_pos numeric_h_pos 3
    norm_num
    linarith
  filter_upwards [hlim.eventually (lt_mem_nhds hstrict),eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hh : (h:ℝ)^3/7569 ≤ ((tailGap n:ℝ)/(n:ℝ))^3/(86.5:ℝ)^2-C*(1/(n:ℝ)) := hn.le
  have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)^3)
  convert hmul using 1
  field_simp


theorem strong_overlap_saving :
    ∀ᶠ n : ℕ in atTop, ∀ z : Pick n,
      (h:ℝ)^3/7569*(n:ℝ)^3 ≤
      (∑ i ∈ divergentBand n, strongHighGain n (life n i) (negExponent z i))+
      (∑ t ∈ unusedDepths z false, overlapHoleWeight n t)+
      (∑ t ∈ unusedDepths z true, overlapHoleWeight n t)+
      ∑ t : Fin (jetLength n), tailGain n t.val (exponent (z (.inr (.inr t)))) := by
  obtain ⟨C,hC⟩ := strong_negative_debit
  filter_upwards [hC,strong_overlap_absorb (C+4),overlap_cap_dominates] with n hn ha hcap z
  let x := strongHighQuota n (negExponent z)
  let y := (convHigh z).card
  have hHigh := hn z
  have hTail := tailGain_sum_lower z
  change x^3/1251-C*(n:ℝ)^2 ≤ _ at hHigh
  change (389/(3*(578:ℝ)^2))*(y:ℝ)^3-4*(n:ℝ)^2 ≤ _ at hTail
  have hx : 0 ≤ x := overlap_quota_nonneg n z
  have hy : 0 ≤ (y:ℝ) := Nat.cast_nonneg _
  have hG : tailGap n ≤ highCount n (negExponent z)+y := by
    have hh := convHigh_count z
    change jetLength n-tailStart n ≤ y+highCount n (negExponent z)+2 at hh
    unfold tailGap
    omega
  have hG' : (tailGap n:ℝ) ≤ x+y := by
    have hh : (tailGap n:ℝ) ≤ (highCount n (negExponent z):ℝ)+y := by exact_mod_cast hG
    unfold x strongHighQuota
    rw [← min_add_add_right]
    exact le_min hh (by linarith)
  have hPow := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (tailGap n)) hG' 3
  have hD := div_le_div_of_nonneg_right hPow (by norm_num : (0:ℝ) ≤ 86.5^2)
  have h12 := strong_overlap_cubics hx hy
  have h₁ : x^3/(35.5:ℝ)^2 ≤ x^3/1251 :=
    div_le_div_of_nonneg_left (pow_nonneg hx _) (by norm_num) (by norm_num)
  have h₂ : (y:ℝ)^3/(51:ℝ)^2 ≤ (389/(3*(578:ℝ)^2))*(y:ℝ)^3 := by
    have hm := mul_le_mul_of_nonneg_right (by norm_num : 1/(51:ℝ)^2 ≤ 389/(3*(578:ℝ)^2)) (pow_nonneg hy 3)
    linarith only [hm]
  change _ ≤ _+_+_+∑ t : Fin (jetLength n), tailGain n t.val (convExponent z t)
  linarith only [ha,hHigh,hTail,hD,h12,h₁,h₂]

end FibFrame.Gates
