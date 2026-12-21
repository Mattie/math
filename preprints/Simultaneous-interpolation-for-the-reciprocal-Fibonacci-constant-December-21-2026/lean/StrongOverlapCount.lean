module

public import StrongOverlapColumns

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology

theorem col_eq_of_depth_side {n : ℕ} {i j : Col n}
    (h₁ : side i = side j) (h₂ : exponent i = exponent j) : i = j := by
  cases i <;> cases j <;> simp_all [side,exponent,Fin.ext_iff]

def usedLowSide {n : ℕ} (z : Pick n) (right : Bool) : Finset (DivergentIndex n) :=
  (divergentBand n).filter fun i =>
    side (z (negRow i)) = right ∧ negExponent z i < hiStart n

theorem usedLowSide_compl {n : ℕ} (z : Pick n) (r : Bool) :
    (unusedDepths z r).card + (usedLowSide z r).card = hiStart n := by
  classical
  let S := (usedLowSide z r).image (negExponent z)
  have hS : S ⊆ range (hiStart n) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (mem_filter.mp hi).2.2
  have hEq : unusedDepths z r = range (hiStart n) \ S := by
    ext t
    simp only [mem_unusedDepths,Finset.mem_sdiff,mem_range]
    constructor
    · rintro ⟨ht,hn⟩
      refine ⟨ht,fun h => ?_⟩
      obtain ⟨i,hi,he⟩ := mem_image.mp h
      exact hn ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2.1,he⟩
    · rintro ⟨ht,hn⟩
      refine ⟨ht,fun h => ?_⟩
      obtain ⟨i,hi,hs,he⟩ := h
      exact hn (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hs,by simpa only [he]⟩,he⟩)
  have hI : Set.InjOn (negExponent z) (usedLowSide z r) := by
    intro i hi k hk he
    have hi' := (mem_filter.mp hi).2.1
    have hk' := (mem_filter.mp hk).2.1
    exact negRow_injective n (z.injective (col_eq_of_depth_side (hi'.trans hk'.symm) he))
  rw [hEq,card_sdiff_of_subset hS,card_range,show S.card=(usedLowSide z r).card from card_image_of_injOn hI]
  have := (card_le_card hS)
  rw [card_range,show S.card=(usedLowSide z r).card from card_image_of_injOn hI] at this
  omega

theorem usedLowSides_card {n : ℕ} (z : Pick n) :
    (usedLowSide z false).card+(usedLowSide z true).card+highCount n (negExponent z) =
      negCount n+jetLength n := by
  classical
  have He : (usedLowSide z false) ∪ (usedLowSide z true) =
      (divergentBand n).filter fun i => negExponent z i < hiStart n := by
    ext i
    cases h : side (z (negRow i)) <;> simp [usedLowSide,h]
  have hd : Disjoint (usedLowSide z false) (usedLowSide z true) := by
    rw [disjoint_left]
    intro i hf ht
    have h := ((mem_filter.mp hf).2.1).symm.trans ((mem_filter.mp ht).2.1)
    cases h
  rw [← card_union_of_disjoint hd,He]
  simpa only [not_lt,highCount,divergent_card] using card_filter_add_card_filter_not
    (s:=divergentBand n) (fun i => negExponent z i < hiStart n)

theorem highCount_le_missing {n : ℕ} (z : Pick n) :
    highCount n (negExponent z) ≤ (unusedDepths z false).card+(unusedDepths z true).card := by
  have hleft := usedLowSide_compl z false
  have hright := usedLowSide_compl z true
  have hu := usedLowSides_card z
  have h : jetLength n+negCount n ≤ 2*hiStart n := by
    have hh := Nat.le_ceil (bLevel n 0)
    change bLevel n 0 ≤ (hiStart n:ℝ) at hh
    unfold bLevel at hh
    simp only [Nat.cast_zero,mul_zero,sub_zero] at hh
    have hs := (le_max_right 0 (((jetLength n:ℝ)+negCount n)/2)).trans hh
    exact_mod_cast (show (jetLength n:ℝ)+negCount n ≤ 2*hiStart n by linarith)
  omega

theorem overlap_both_holes {n : ℕ} (hn : 0 < n) (z : Pick n) :
    (highCount n (negExponent z):ℝ)^3/(12*negK)-100*(n:ℝ)^2 ≤
      (∑ t ∈ unusedDepths z false, overlapHoleWeight n t)+
      ∑ t ∈ unusedDepths z true, overlapHoleWeight n t := by
  let x := ((unusedDepths z false).card:ℝ)
  let y := ((unusedDepths z true).card:ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have hxy := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (highCount n (negExponent z)))
    (show (highCount n (negExponent z):ℝ) ≤ x+y by unfold x y; exact_mod_cast highCount_le_missing z) 3
  have hxy' := overlap_hole_cubics hx hy
  have hJ := hiStart_double n
  have hJI : (2:ℝ)*hiStart n ≤ (jetLength n:ℝ)+negCount n+2 := by exact_mod_cast hJ
  have hJb : (jetLength n:ℝ) ≤ n := by exact_mod_cast jetLength_le n
  have hNb := negCount_bound n
  have hh (r : Bool) : ((unusedDepths z r).card:ℝ) ≤ (hiStart n:ℝ) := by
    have hc := usedLowSide_compl z r
    exact_mod_cast (show (unusedDepths z r).card ≤ hiStart n by omega)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hxb : x ≤ 67*(n:ℝ) := by unfold x; linarith [hh false]
  have hyb : y ≤ 67*(n:ℝ) := by unfold y; linarith [hh true]
  have hne : 0 ≤ (67*(n:ℝ)) := by positivity
  have hxx := pow_le_pow_left₀ hx hxb 2
  have hyy := pow_le_pow_left₀ hy hyb 2
  have h0 := unusedDepths_mass z false
  have h1 := unusedDepths_mass z true
  change x^3/(3*negK)-x^2/negK ≤ _ at h0
  change y^3/(3*negK)-y^2/negK ≤ _ at h1
  norm_num [negK] at h0 h1 ⊢
  nlinarith only [h0,h1,hxy,hxy',hxx,hyy]

end FibFrame.Gates
