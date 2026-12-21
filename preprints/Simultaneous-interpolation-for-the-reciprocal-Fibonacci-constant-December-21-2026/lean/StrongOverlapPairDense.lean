module

public import StrongOverlapPair
public import StrongOverlapDense

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Filter Topology Finset Thin Packed
open FibonacciSpacing.Numeric
open scoped PowerSeries

def wholeTailGain (n t j : ℕ) : ℝ := ((t-(topDeg n-j):ℕ):ℝ)^2/578

theorem whole_mixed_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ Q : Denominators n,
      (∀ t, (Q t).coeff 0 = 1) ∧
      ∀ t : Taylor n, ∀ q : Col n, ‖mixedEntry Q t (side q) (topDeg n-exponent q)‖ ≤
        Real.exp (C*n - jetPhiLog * wholeTailGain n t.val (exponent q)) := by
  obtain ⟨A,B,C,hA,hB,hC,hG⟩ := plusJet_entire_overlap
  refine ⟨A,hA,fun n _ => ⟨entireDenominators n B,fun t => entireDenominators_const hB t,?_⟩⟩
  intro t q
  let l := topDeg n-exponent q
  have hh := entireRowCoeff_bound A B C (by simpa only [jetPhiLog] using hG) t.val l (side q)
  rw [entire_mixedEntry B C hC]
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  unfold wholeTailGain
  have htn : (t.val:ℝ) ≤ n := by exact_mod_cast t.isLt.le.trans (jetLength_le n)
  have hl : ((t.val-l:ℕ):ℝ) ≤ n := (Nat.cast_le.mpr (Nat.sub_le ..)).trans htn
  dsimp only [l] at *
  linarith only [mul_le_mul_of_nonneg_left hl hA]

def jointRows (n : ℕ) : Finset (Row n) :=
  ((univ : Finset (Fin (jetLength n))).filter fun i => tailStart n+2 ≤ i.val).map (convRowEmb n)

theorem jointRows_count (n : ℕ) : (jointRows n).card = tailGap n := by
  rw [jointRows,card_map,window_card,tailGap]

theorem jointRows_subset (n : ℕ) : jointRows n ⊆ denseConvRows n := by
  apply map_subset_map.mpr
  intro i hi
  have h := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem joint_tail_sum {n : ℕ} (z : Pick n) :
    (∑ i ∈ jointRows n, wholeLagGain z denseConvDepth i) ≤
      ∑ t : Fin (jetLength n), wholeTailGain n t.val (convExponent z t) := by
  rw [jointRows,sum_map]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ?_)
  unfold wholeLagGain
  positivity

theorem joint_overlap_absorb (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (h:ℝ)^3/1851*(n:ℝ)^3 ≤ (tailGap n:ℝ)^3/1850-C*(n:ℝ)^2 := by
  have hlim := (((tailGap_lim.pow 3).div_const (1850:ℝ))).sub
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul C)
  have hstrict : (h:ℝ)^3/1851 < (h:ℝ)^3/1850-C*0 := by
    have hpos := pow_pos numeric_h_pos 3
    norm_num
    linarith
  filter_upwards [hlim.eventually (lt_mem_nhds hstrict),eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hh : (h:ℝ)^3/1851 ≤ ((tailGap n:ℝ)/(n:ℝ))^3/1850-C*(1/(n:ℝ)) := hn.le
  have hmul := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ)^3)
  convert hmul using 1
  field_simp

theorem joint_dense_saving :
    ∀ᶠ n : ℕ in atTop, ∀ z : Pick n,
      (h:ℝ)^3/1851*(n:ℝ)^3 ≤
      (∑ i ∈ divergentBand n, strongHighGain n (life n i) (negExponent z i))+
      (∑ t ∈ unusedDepths z false, overlapHoleWeight n t)+
      (∑ t ∈ unusedDepths z true, overlapHoleWeight n t)+
      ∑ t : Fin (jetLength n), wholeTailGain n t.val (exponent (z (.inr (.inr t)))) := by
  obtain ⟨C,hC⟩ := joint_overlap_debit
  filter_upwards [hC,joint_overlap_absorb C,overlap_cap_dominates,counts_all] with n hn ha hcap hc z
  have hsub := jointRows_subset n
  have h := hn z (jointRows n) denseConvDepth ((denseConvRows_disj n).mono_left hsub)
    ((denseConvDepth_inj n).mono hsub) (fun i hi => denseConvDepth_low n i (hsub hi))
    ((card_le_univ _).trans hc.2.2.2.2.2)
    (by rw [jointRows_count]; exact hcap)
  rw [jointRows_count] at h
  exact ha.trans (h.trans (add_le_add_right (joint_tail_sum z) _))

end FibFrame.Gates
