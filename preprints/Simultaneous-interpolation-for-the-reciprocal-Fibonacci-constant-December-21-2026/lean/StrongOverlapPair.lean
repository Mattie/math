module

public import StrongOverlapPacking
public import StrongOverlapTwoCut

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology

def colHoleSlot {n : ℕ} : Col n → HoleSlot
  | .inl i => .inl i.val
  | .inr i => .inr i.val

theorem colHoleSlot_injective (n : ℕ) : Function.Injective (@colHoleSlot n) := by
  intro a b h
  cases a <;> cases b <;> simp_all [colHoleSlot,Fin.ext_iff]

def wholeLagGain {n : ℕ} (z : Pick n) (t : Row n → ℕ) (i : Row n) : ℝ :=
  ((t i-(topDeg n-exponent (z i)):ℕ):ℝ)^2/578

def columnGap {n : ℕ} (z : Pick n) (i : Row n) : ℕ := hiStart n-1-exponent (z i)

/-- Low columns used by the convergent rows are distinct omissions at the divergent end. -/
theorem joint_low_columns {n : ℕ} (z : Pick n) (S : Finset (Row n))
    (hS : Disjoint S ((divergentBand n).map (negRowEmb n))) :
    (∑ i ∈ S, (columnGap z i:ℝ)^2/negK) ≤
      (∑ i ∈ unusedDepths z false, overlapHoleWeight n i)+
      ∑ i ∈ unusedDepths z true, overlapHoleWeight n i := by
  classical
  let T := S.filter fun i => exponent (z i) < hiStart n
  let f : Row n → HoleSlot := colHoleSlot ∘ z
  have hf : Function.Injective f := (colHoleSlot_injective n).comp z.injective
  have hsub : T.image f ⊆ overlapHoleSlots z := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hM,he⟩ := mem_filter.mp hi
    have hg : ¬ ∃ k ∈ divergentBand n, side (z (negRow k)) = side (z i) ∧
        negExponent z k = exponent (z i) := by
      rintro ⟨k,hk,hS',hT⟩
      have ht : negRow k = i := z.injective (col_eq_of_depth_side hS' hT)
      exact disjoint_left.mp hS hM (mem_map.mpr ⟨k,hk,ht⟩)
    have hr : exponent (z i) ∈ unusedDepths z (side (z i)) :=
      mem_unusedDepths.mpr ⟨he,hg⟩
    change f i ∈ _
    cases h : z i with
    | inl b =>
      have hslot : f i = Sum.inl b.val := by simp [f,h,colHoleSlot]
      rw [hslot]
      apply inl_mem_disjSum.mpr
      simpa only [h,side,exponent,Sum.elim_inl] using hr
    | inr b =>
      have hslot : f i = Sum.inr b.val := by simp [f,h,colHoleSlot]
      rw [hslot]
      apply inr_mem_disjSum.mpr
      simpa only [h,side,exponent,Sum.elim_inr] using hr
  have hsum := sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun i => (overlapHoleGap n i:ℝ)^2) (fun i _ _ => sq_nonneg _)
  rw [sum_image hf.injOn] at hsum
  have he (i : Row n) : overlapHoleGap n (f i) = columnGap z i := by
    simp only [f,Function.comp_apply,columnGap,overlapHoleGap]
    cases z i <;> rfl
  simp only [he] at hsum
  rw [← sum_div]
  refine le_trans ?_ (overlapHoleSlots_weight z)
  apply div_le_div_of_nonneg_right _ (by norm_num [negK])
  refine le_trans (le_of_eq ?_) hsum
  symm
  apply sum_subset (filter_subset ..)
  intro i hi hn
  have hh : hiStart n ≤ exponent (z i) := le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
  rw [columnGap,Nat.sub_eq_zero_of_le (show hiStart n-1 ≤ exponent (z i) by omega)]
  norm_num

theorem joint_low_cost (s y l : ℕ) (hl : s ≤ y+l) :
    (s:ℝ)^2/802.5 ≤ (y:ℝ)^2/negK+(l:ℝ)^2/578 := by
  have h : (s:ℝ) ≤ (y:ℝ)+l := by exact_mod_cast hl
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg s) h 2
  norm_num [negK]
  nlinarith only [hsq,sq_nonneg (1156*(y:ℝ)-449*l)]

/-- Distinguish the two columns of the same degree by consecutive labels. -/
theorem joint_high_rows {n : ℕ} (z : Pick n) (S : Finset (Row n)) (t : Row n → ℕ)
    (hinj : Set.InjOn t S) (ht : ∀ i ∈ S, tailStart n ≤ t i) :
    ((highConvSet z S).card:ℝ)^3/(41.04:ℝ)^2-((highConvSet z S).card:ℝ)^2 ≤
      ∑ i ∈ S, (wholeLagGain z t i + (columnGap z i:ℝ)^2/negK -
        ((t i-tailStart n:ℕ):ℝ)^2/802.5) := by
  classical
  let T := highConvSet z S
  let r (i : Row n) := t i-tailStart n
  let c (i : Row n) := exponent (z i)-hiStart n
  let a (i : Row n) := 2*c i+if side (z i) then 1 else 0
  have hr : Set.InjOn r T := by
    intro i hi j hj he
    apply hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1
    have h₁ := ht i (mem_filter.mp hi).1
    have h₂ := ht j (mem_filter.mp hj).1
    change t i-tailStart n=t j-tailStart n at he
    omega
  have hMult (u : ℕ) : (T.filter fun i => c i=u).card ≤ 2 := by
    refine (card_le_card ?_).trans (depth_fiber_card T z (u+hiStart n))
    intro i hi
    have h := mem_filter.mp hi
    have hi' := (mem_filter.mp h.1).2
    have he := h.2
    change exponent (z i)-hiStart n=u at he
    exact mem_filter.mpr ⟨h.1,by omega⟩
  have ha : Set.InjOn a T := by
    intro i hi j hj he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    unfold a c at he
    apply z.injective
    apply source_ext
    · split_ifs at he <;> simp_all only [Bool.not_eq_true] <;> omega
    · split_ifs at he <;> omega
  have hcap (i : Row n) (_ : i ∈ T) : a i ≤ 2*(c i+1) := by
    unfold a
    split <;> omega
  have h := joint_high_charge T r c a hr hMult ha hcap
  refine h.trans (le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
    (show T ⊆ S from filter_subset ..) ?_))
  · apply sum_congr rfl
    intro i hi
    have hj : hiStart n ≤ exponent (z i) := (mem_filter.mp hi).2
    have hN : exponent (z i) ≤ topDeg n := Nat.le_of_lt_succ (exponent_lt (z i))
    have hT := ht i (mem_filter.mp hi).1
    have he : t i-(topDeg n-exponent (z i)) = r i+c i+1 := by
      unfold r c tailStart
      unfold tailStart at hT
      omega
    have hy : columnGap z i = 0 := by unfold columnGap; omega
    rw [wholeLagGain,he,hy,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    simp [r]
  · intro i _ _
    rw [sub_nonneg,add_comm]
    apply joint_low_cost
    unfold columnGap tailStart
    omega

/-- A single Taylor row pays its squared offset using its own lag and its
unused column at the opposite end.  High columns also pay the mixed moment. -/
theorem joint_overlap_debit :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (z : Pick n) (S : Finset (Row n)) (t : Row n → ℕ),
      Disjoint S ((divergentBand n).map (negRowEmb n)) →
      Set.InjOn t S → (∀ i ∈ S, tailStart n ≤ t i) →
      S.card ≤ n →
      (S.card:ℝ) ≤ (389/2:ℝ)*((jetLength n:ℝ)+negCount n)/negK →
      (S.card:ℝ)^3/1850-C*(n:ℝ)^2 ≤
        (∑ i ∈ divergentBand n, strongHighGain n (life n i) (negExponent z i))+
        (∑ i ∈ unusedDepths z false, overlapHoleWeight n i)+
        (∑ i ∈ unusedDepths z true, overlapHoleWeight n i)+
        ∑ i ∈ S, wholeLagGain z t i := by
  obtain ⟨C,hC⟩ := negative_strong_high_aggregate
  refine ⟨C+3,?_⟩
  filter_upwards [hC] with n hn z S t hS hI ht hN hc
  classical
  let m := (highConvSet z S).card
  have hms : m ≤ S.card := card_filter_le S _
  let q := S.card-m
  have hq : q+m = S.card := Nat.sub_add_cancel hms
  have hqN : q ≤ n := (Nat.sub_le ..).trans hN
  have hcount := highConvSet_count z S hS
  have hqHi : q ≤ highCount n (negExponent z)+2 := by
    change S.card ≤ m+_+2 at hcount
    omega
  have hn' := hn (negExponent z) (negative_exponent_fiber z)
  let x := strongHighQuota n (negExponent z)
  have hx : 0 ≤ x := overlap_quota_nonneg n z
  have hxq : (q:ℝ)-2 ≤ x := by
    have hq' : (q:ℝ) ≤ (highCount n (negExponent z):ℝ)+2 := by exact_mod_cast hqHi
    have hqs : (q:ℝ) ≤ S.card := by exact_mod_cast Nat.sub_le S.card m
    unfold x strongHighQuota
    exact le_min (by linarith) (by linarith)
  have hxCub := cubic_tangent_ge hx (Nat.cast_nonneg (α:=ℝ) q)
  have hqDer := mul_le_mul_of_nonneg_left (show -(2:ℝ) ≤ x-q by linarith)
    (by positivity : 0 ≤ 3*(q:ℝ)^2)
  have hx' : (q:ℝ)^3-6*(q:ℝ)^2 ≤ x^3 := by linarith only [hqDer,hxCub]
  have hqSq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) q) (Nat.cast_le.mpr hqN : (q:ℝ) ≤ n) 2
  change x^3/(12*(389/2:ℝ))-C*(n:ℝ)^2 ≤ _ at hn'
  have hHigh : (q:ℝ)^3/2334-(C+1)*(n:ℝ)^2 ≤
      ∑ i ∈ divergentBand n, strongHighGain n (life n i) (negExponent z i) := by
    norm_num at hn'
    nlinarith only [hn',hx',hqSq,sq_nonneg (q:ℝ)]
  have hLow := joint_low_columns z S hS
  have hP := joint_high_rows z S t hI ht
  rw [sum_sub_distrib,sum_add_distrib,← sum_div (s:=S) (a:=(802.5:ℝ))] at hP
  have hi : Set.InjOn (fun i => t i-tailStart n) S := by
    intro i h₁ j h₂ he
    apply hI h₁ h₂
    change t i-tailStart n = t j-tailStart n at he
    have hti := ht i h₁
    have htj := ht j h₂
    omega
  have hR := joint_squares S _ hi
  have hCub := joint_cubics (Nat.cast_nonneg (α:=ℝ) q) (Nat.cast_nonneg (α:=ℝ) m)
  rw [← Nat.cast_add,hq] at hCub
  have hmSq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) m)
    (Nat.cast_le.mpr (hms.trans hN) : (m:ℝ) ≤ n) 2
  have hsSq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) S.card)
    (Nat.cast_le.mpr hN : (S.card:ℝ) ≤ n) 2
  unfold m at hCub hmSq
  norm_num at hCub hP
  linarith only [hHigh,hLow,hP,hR,hCub,hmSq,hsSq,sq_nonneg (n:ℝ)]

end FibFrame.Gates
