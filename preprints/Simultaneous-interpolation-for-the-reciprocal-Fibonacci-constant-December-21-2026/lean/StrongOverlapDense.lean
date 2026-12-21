module

public import StrongOverlapGroup
public import StrongOverlapMixed

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciSpacing.Numeric

def denseConvRows (n : ℕ) : Finset (Row n) :=
  ((univ : Finset (Fin (jetLength n))).filter fun i => tailStart n ≤ i.val).map (convRowEmb n)

def denseConvDepth {n : ℕ} : Row n → ℕ
  | .inr (.inr i) => i.val
  | _ => 0

theorem denseConvRows_count (n : ℕ) :
    (denseConvRows n).card = jetLength n-tailStart n := by
  rw [denseConvRows,card_map,window_card]

theorem denseConvRows_disj (n : ℕ) :
    Disjoint (denseConvRows n) ((divergentBand n).map (negRowEmb n)) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨t,_,rfl⟩ := mem_map.mp hi
  obtain ⟨r,_,hr⟩ := mem_map.mp hj
  cases r with
  | inl r => cases hr
  | inr r => cases Sum.inr.inj hr

theorem denseConvDepth_inj (n : ℕ) : Set.InjOn (@denseConvDepth n) (denseConvRows n) := by
  intro i hi j hj h
  obtain ⟨s,_,rfl⟩ := mem_map.mp hi
  obtain ⟨t,_,rfl⟩ := mem_map.mp hj
  change s.val = t.val at h
  exact congrArg (convRowEmb n) (Fin.ext h)

theorem denseConvDepth_low (n : ℕ) :
    ∀ i ∈ denseConvRows n, tailStart n ≤ denseConvDepth i := by
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hi
  exact (mem_filter.mp ht).2

theorem dense_tail_sum {n : ℕ} (z : Pick n) :
    (∑ i ∈ denseConvRows n, fullConvGain z denseConvDepth i) ≤
      ∑ t : Fin (jetLength n), entireTailGain n t.val (convExponent z t) := by
  rw [denseConvRows,sum_map]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ?_)
  change 0 ≤ entireTailGain n i.val (convExponent z i)
  unfold entireTailGain
  split <;> positivity

theorem dense_overlap_absorb (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (h:ℝ)^3/4560*(n:ℝ)^3 ≤ (tailGap n:ℝ)^3/4555-C*(n:ℝ)^2 := by
  have hlim := (((tailGap_lim.pow 3).div_const (4555:ℝ))).sub
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul C)
  have hstrict : (h:ℝ)^3/4560 < (h:ℝ)^3/4555-C*0 := by
    have hpos := pow_pos numeric_h_pos 3
    norm_num
    linarith
  filter_upwards [hlim.eventually (lt_mem_nhds hstrict),eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hh : (h:ℝ)^3/4560 ≤ ((tailGap n:ℝ)/(n:ℝ))^3/4555-C*(1/(n:ℝ)) := hn.le
  have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)^3)
  convert hmul using 1
  field_simp

theorem dense_overlap_saving :
    ∀ᶠ n : ℕ in atTop, ∀ z : Pick n,
      (h:ℝ)^3/4560*(n:ℝ)^3 ≤
      (∑ i ∈ divergentBand n, strongHighGain n (life n i) (negExponent z i))+
      (∑ t ∈ unusedDepths z false, overlapHoleWeight n t)+
      (∑ t ∈ unusedDepths z true, overlapHoleWeight n t)+
      ∑ t : Fin (jetLength n), entireTailGain n t.val (exponent (z (.inr (.inr t)))) := by
  obtain ⟨C,hC⟩ := full_overlap_debit
  filter_upwards [hC,dense_overlap_absorb C,overlap_cap_dominates,counts_all] with n hn ha hcap hc z
  have hcard : (Fintype.card (Row n):ℝ) ≤ n := by exact_mod_cast hc.2.2.2.2.2
  have hEq : (denseConvRows n).card-2 = tailGap n := by
    rw [denseConvRows_count,tailGap]
    omega
  have h := hn z (denseConvRows n) denseConvDepth (denseConvRows_disj n)
    (denseConvDepth_inj n) (denseConvDepth_low n) hcard (by rw [hEq]; exact hcap)
  rw [hEq] at h
  have htail := dense_tail_sum z
  exact ha.trans (h.trans (add_le_add_right htail _))

end FibFrame.Gates
