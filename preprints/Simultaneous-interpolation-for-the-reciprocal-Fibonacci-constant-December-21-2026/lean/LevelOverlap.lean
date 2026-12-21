module

public import LevelOverlapPade
public import Radius

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Filter Topology Finset
open FibonacciSpacing.Numeric

theorem overlap_cubics {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3/(122:ℝ)^2 ≤ x^3/(71:ℝ)^2+y^3/(51:ℝ)^2 := by
  let t := (x+y)/122
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 := mul_nonneg (sq_nonneg (x/71-t)) (show 0 ≤ x/71+2*t by positivity)
  have h2 := mul_nonneg (sq_nonneg (y/51-t)) (show 0 ≤ y/51+2*t by positivity)
  unfold t at h1 h2
  nlinarith only [h1,h2]

theorem numeric_h_pos : 0 < (h:ℝ) := by
  have h := parameters.2.2.2.2.2.1
  exact_mod_cast (show 0 < FibonacciSpacing.Numeric.h by unfold FibonacciSpacing.Numeric.h; linarith)

theorem hiStart_lim :
    Tendsto (fun n : ℕ => (hiStart n:ℝ)/(n:ℝ)) atTop (𝓝 (((j:ℝ)+(d:ℝ))/2)) := by
  have hN : Tendsto (fun n : ℕ => (negCount n:ℝ)/(n:ℝ)) atTop (𝓝 (d:ℝ)) := by
    simpa only [negCount,Bool.false_eq_true,ite_false] using band_card_lim false
  have h := (jetLength_lim.add hN).div_const 2
  have h' : Tendsto (fun n : ℕ => ((jetLength n:ℝ)+negCount n)/2/(n:ℝ)) atTop
      (𝓝 (((j:ℝ)+(d:ℝ))/2)) := by
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change ((jetLength n:ℝ)/(n:ℝ)+(negCount n:ℝ)/(n:ℝ))/2 =
      ((jetLength n:ℝ)+negCount n)/2/(n:ℝ)
    ring
  have hU := h'.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  simp only [add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' hU ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hb : bLevel n 0 = ((jetLength n:ℝ)+negCount n)/2 := by
      unfold bLevel
      simp only [Nat.cast_zero,mul_zero,sub_zero]
      exact max_eq_right (by positivity)
    rw [← hb]
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hh : 2*(hiStart n:ℝ) ≤ (jetLength n:ℝ)+negCount n+2 := by exact_mod_cast hiStart_double n
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem top_plus_one_lim :
    Tendsto (fun n : ℕ => ((topDeg n:ℝ)+1)/(n:ℝ)) atTop (𝓝 ((R:ℝ)/2)) := by
  simpa only [←add_div,add_zero] using
    inputDegree_lim.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))

theorem tailStart_lim :
    Tendsto (fun n : ℕ => (tailStart n:ℝ)/(n:ℝ)) atTop
      (𝓝 (((j:ℝ)+(D:ℝ)+(M:ℝ))/2)) := by
  have hDiff : (R:ℝ)/2-((j:ℝ)+(d:ℝ))/2 = ((j:ℝ)+(D:ℝ)+(M:ℝ))/2 := by
    push_cast [R]
    ring
  have hpos : 0 < ((j:ℝ)+(D:ℝ)+(M:ℝ))/2 := by
    norm_num [j,D,FibonacciSpacing.Numeric.pos,a,b,u,z,i,M,l,r]
  have hlt : ((j:ℝ)+(d:ℝ))/2 < (R:ℝ)/2 := by linarith
  have hL := top_plus_one_lim.sub hiStart_lim
  rw [hDiff] at hL
  refine hL.congr' ?_
  filter_upwards [hiStart_lim.eventually_lt top_plus_one_lim hlt,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have h : hiStart n ≤ topDeg n+1 := by
    have hh := (div_lt_div_iff_of_pos_right (show (0:ℝ) < n by exact_mod_cast hn0)).mp hn
    exact_mod_cast hh.le
  change ((topDeg n:ℝ)+1)/(n:ℝ)-(hiStart n:ℝ)/(n:ℝ) = _
  unfold tailStart
  rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one,sub_div]

def tailGap (n : ℕ) : ℕ := jetLength n-(tailStart n+2)

theorem tailGap_lim : Tendsto (fun n : ℕ => (tailGap n:ℝ)/(n:ℝ)) atTop (𝓝 (h:ℝ)) := by
  have hs := tailStart_lim.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2)
  have he : (j:ℝ)-(((j:ℝ)+(D:ℝ)+(M:ℝ))/2+2*0) = (h:ℝ) := by push_cast [h]; ring
  have hlt : ((j:ℝ)+(D:ℝ)+(M:ℝ))/2+2*0 < (j:ℝ) := by linarith [numeric_h_pos]
  have hl := jetLength_lim.sub hs
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [hs.eventually_lt jetLength_lim hlt,eventually_gt_atTop (0:ℕ)] with n hn hn0
  change (tailStart n:ℝ)/(n:ℝ)+2*(1/(n:ℝ)) < (jetLength n:ℝ)/(n:ℝ) at hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hD : tailStart n+2 ≤ jetLength n := by
    rw [← mul_div_assoc,mul_one,← add_div] at hn
    exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hn).le
  change (jetLength n:ℝ)/(n:ℝ)-((tailStart n:ℝ)/(n:ℝ)+2*(1/(n:ℝ))) = _
  unfold tailGap
  rw [Nat.cast_sub hD,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem overlap_absorb (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (h:ℝ)^3/15000*(n:ℝ)^3 ≤ (tailGap n:ℝ)^3/(122:ℝ)^2-C*(n:ℝ)^2 := by
  have hlim := (((tailGap_lim.pow 3).div_const ((122:ℝ)^2)).sub
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul C))
  have hstrict : (h:ℝ)^3/15000 < (h:ℝ)^3/(122:ℝ)^2-C*0 := by
    have hpos := pow_pos numeric_h_pos 3
    norm_num
    linarith
  filter_upwards [hlim.eventually (lt_mem_nhds hstrict),eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hh : (h:ℝ)^3/15000 ≤ ((tailGap n:ℝ)/(n:ℝ))^3/(122:ℝ)^2-C*(1/(n:ℝ)) := hn.le
  have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)^3)
  convert hmul using 1
  field_simp

theorem overlap_saving :
    ∀ᶠ n : ℕ in atTop, ∀ z : Row n ↪ Col n,
      (h:ℝ)^3/15000*(n:ℝ)^3 ≤
      (∑ i ∈ divergentBand n, highGain n (life n i) (negExponent z i)) +
      (∑ t : Fin (jetLength n), tailGain n t.val (exponent (z (.inr (.inr t))))) := by
  obtain ⟨C,hC⟩ := negative_high_aggregate
  filter_upwards [hC,overlap_absorb (C+4)] with n hn ha z
  let x := highCount n (negExponent z)
  let y := (convHigh z).card
  have hHigh := hn (negExponent z) (negative_exponent_fiber z)
  have hTail := tailGain_sum_lower z
  change (x:ℝ)^3/(12*419)-C*(n:ℝ)^2 ≤ _ at hHigh
  change (389/(3*(578:ℝ)^2))*(y:ℝ)^3-4*(n:ℝ)^2 ≤ _ at hTail
  have hx : 0 ≤ (x:ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ (y:ℝ) := Nat.cast_nonneg _
  have hG : tailGap n ≤ x+y := by
    have hh := convHigh_count z
    change jetLength n-tailStart n ≤ y+x+2 at hh
    unfold tailGap
    omega
  have hPow := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (tailGap n))
    (show (tailGap n:ℝ) ≤ (x:ℝ)+y by exact_mod_cast hG) 3
  have hD := div_le_div_of_nonneg_right hPow (by norm_num : (0:ℝ) ≤ 122^2)
  have h12 := overlap_cubics hx hy
  have h₁ : (x:ℝ)^3/(71:ℝ)^2 ≤ (x:ℝ)^3/(12*419) :=
    div_le_div_of_nonneg_left (pow_nonneg hx _) (by norm_num) (by norm_num)
  have h₂ : (y:ℝ)^3/(51:ℝ)^2 ≤ (389/(3*(578:ℝ)^2))*(y:ℝ)^3 := by
    have hm := mul_le_mul_of_nonneg_right (by norm_num : 1/(51:ℝ)^2 ≤ 389/(3*(578:ℝ)^2)) (pow_nonneg hy 3)
    linarith only [hm]
  change _ ≤ (∑ i ∈ divergentBand n, highGain n (life n i) (negExponent z i))+
    (∑ t : Fin (jetLength n), tailGain n t.val (convExponent z t))
  linarith only [ha,hHigh,hTail,hD,h12,h₁,h₂]

end FibFrame.Gates
