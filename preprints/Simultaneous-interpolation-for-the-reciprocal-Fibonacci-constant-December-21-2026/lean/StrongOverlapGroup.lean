module

public import StrongOverlapLag
public import StrongOverlapDebit

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology

def highConvSet {n : ℕ} (z : Pick n) (S : Finset (Row n)) : Finset (Row n) :=
  S.filter fun i => hiStart n ≤ exponent (z i)

theorem highConvSet_count {n : ℕ} (z : Pick n) (S : Finset (Row n))
    (hS : Disjoint S ((divergentBand n).map (negRowEmb n))) :
    S.card ≤ (highConvSet z S).card+highCount n (negExponent z)+2 := by
  classical
  let A₀ := (divergentBand n).filter fun i => negExponent z i < hiStart n
  let A := A₀.map (negRowEmb n)
  let B := S.filter fun i => exponent (z i) < hiStart n
  have hAB : Disjoint A B := hS.symm.mono
    (map_subset_map.mpr (filter_subset ..)) (filter_subset ..)
  have hsub : A∪B ⊆ (univ : Finset (Row n)).filter fun i => exponent (z i)<hiStart n := by
    intro i hi
    rcases mem_union.mp hi with ha|hb
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩
  have hC := (card_le_card hsub).trans (row_depth_count z (hiStart n))
  rw [card_union_of_disjoint hAB,show A.card = A₀.card from card_map (negRowEmb n)] at hC
  have he : A₀.card+highCount n (negExponent z) = jetLength n+negCount n := by
    simpa only [A₀,highCount,not_lt,divergent_card,add_comm] using
      card_filter_add_card_filter_not (s:=divergentBand n) (fun i => negExponent z i < hiStart n)
  have hb : B.card+(highConvSet z S).card = S.card := by
    simpa only [B,highConvSet,not_lt] using
      card_filter_add_card_filter_not (s:=S) (fun i => exponent (z i) < hiStart n)
  have := hiStart_double n
  omega

def fullConvGain {n : ℕ} (z : Pick n) (t : Row n → ℕ) (i : Row n) : ℝ :=
  if hiStart n ≤ exponent (z i) then ((t i-(topDeg n-exponent (z i)):ℕ):ℝ)^2/578 else 0

theorem fullConvGain_sum {n : ℕ} (z : Pick n) (S : Finset (Row n)) (t : Row n → ℕ)
    (hinj : Set.InjOn t S) (ht : ∀ i ∈ S, tailStart n ≤ t i) :
    ((highConvSet z S).card:ℝ)^3/1028-((highConvSet z S).card:ℝ)^2 ≤
      ∑ i ∈ S, fullConvGain z t i := by
  classical
  let T := highConvSet z S
  let r (i : Row n) := t i-tailStart n
  let c (i : Row n) := exponent (z i)-hiStart n
  have hr : Set.InjOn r T := by
    intro i hi j hj he
    apply hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1
    have h₁ := ht i (mem_filter.mp hi).1
    have h₂ := ht j (mem_filter.mp hj).1
    change t i-tailStart n=t j-tailStart n at he
    omega
  have hMult (u : ℕ) : (T.filter fun i => c i=u).card ≤ 2 := by
    apply (card_le_card (t:=T.filter fun i => exponent (z i)=u+hiStart n) ?_).trans
      (depth_fiber_card T z (u+hiStart n))
    intro i hi
    have h := mem_filter.mp hi
    have hi' := (mem_filter.mp h.1).2
    have he := h.2
    change exponent (z i)-hiStart n=u at he
    exact mem_filter.mpr ⟨h.1,by omega⟩
  have hl := entire_overlap_credit T r c hr hMult
  have hTax : (∑ i ∈ S, fullConvGain z t i) =
      (∑ i ∈ T, ((r i:ℝ)+(c i:ℝ)+1)^2)/578 := by
    unfold fullConvGain
    rw [← sum_filter, ← sum_div]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hj : hiStart n ≤ exponent (z i) := (mem_filter.mp hi).2
    have hN : exponent (z i) ≤ topDeg n := Nat.le_of_lt_succ (exponent_lt (z i))
    have hT : tailStart n ≤ t i := ht i (mem_filter.mp hi).1
    have he : t i-(topDeg n-exponent (z i)) = r i+c i+1 := by
      unfold r c tailStart
      unfold tailStart at hT
      omega
    rw [he,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith only [hl,hTax]

theorem full_overlap_cubics {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3/(67.47:ℝ)^2 ≤ x^3/(35.4:ℝ)^2+y^3/(32.07:ℝ)^2 := by
  let t := (x+y)/67.47
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 := mul_nonneg (sq_nonneg (x/35.4-t)) (show 0 ≤ x/35.4+2*t by positivity)
  have h2 := mul_nonneg (sq_nonneg (y/32.07-t)) (show 0 ≤ y/32.07+2*t by positivity)
  unfold t at h1 h2
  norm_num at h1 h2 ⊢
  nlinarith only [h1,h2]

theorem full_overlap_debit :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (z : Pick n) (S : Finset (Row n)) (t : Row n → ℕ),
      Disjoint S ((divergentBand n).map (negRowEmb n)) →
      Set.InjOn t S → (∀ i ∈ S, tailStart n ≤ t i) →
      (Fintype.card (Row n):ℝ) ≤ n →
      ((S.card-2:ℕ):ℝ) ≤ (389/2:ℝ)*((jetLength n:ℝ)+negCount n)/negK →
      ((S.card-2:ℕ):ℝ)^3/4555-C*(n:ℝ)^2 ≤
        (∑ i ∈ divergentBand n, strongHighGain n (life n i) (negExponent z i))+
        (∑ i ∈ unusedDepths z false, overlapHoleWeight n i)+
        (∑ i ∈ unusedDepths z true, overlapHoleWeight n i)+
        ∑ i ∈ S, fullConvGain z t i := by
  obtain ⟨C,hC⟩ := strong_negative_debit
  refine ⟨C+1,?_⟩
  filter_upwards [hC] with n hneg z S t hS hinj ht hcard hc
  let x := strongHighQuota n (negExponent z)
  let y := ((highConvSet z S).card:ℝ)
  have hx : 0 ≤ x := overlap_quota_nonneg n z
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hN := hneg z
  change x^3/1251-C*(n:ℝ)^2 ≤ _ at hN
  have hP := fullConvGain_sum z S t hinj ht
  change y^3/1028-y^2 ≤ _ at hP
  have hcount := highConvSet_count z S hS
  have hG : ((S.card-2:ℕ):ℝ) ≤ (highCount n (negExponent z):ℝ)+y := by
    unfold y
    exact_mod_cast (show S.card-2 ≤ highCount n (negExponent z)+(highConvSet z S).card by omega)
  have hG' : ((S.card-2:ℕ):ℝ) ≤ x+y := by
    unfold x strongHighQuota
    rw [← min_add_add_right]
    exact le_min hG (by linarith)
  have hCub := pow_le_pow_left₀ (Nat.cast_nonneg (S.card-2)) hG' 3
  have hxy := full_overlap_cubics hx hy
  have h₁ : x^3/(35.4:ℝ)^2 ≤ x^3/1251 :=
    div_le_div_of_nonneg_left (pow_nonneg hx _) (by norm_num) (by norm_num)
  have h₂ : y^3/(32.07:ℝ)^2 ≤ y^3/1028 :=
    div_le_div_of_nonneg_left (pow_nonneg hy _) (by norm_num) (by norm_num)
  have h₃ : (x+y)^3/4555 ≤ (x+y)^3/(67.47:ℝ)^2 :=
    div_le_div_of_nonneg_left (pow_nonneg (add_nonneg hx hy) _) (by norm_num) (by norm_num)
  have hby : y ≤ n := by
    have hh : y ≤ (Fintype.card (Row n):ℝ) := by
      unfold y
      exact_mod_cast (show (highConvSet z S).card ≤ Fintype.card (Row n) from card_le_univ _)
    exact hh.trans hcard
  have hby' := pow_le_pow_left₀ hy hby 2
  norm_num at hxy h₁ h₂ h₃
  linarith only [hN,hP,hCub,hxy,h₁,h₂,h₃,hby']

end FibFrame.Gates
