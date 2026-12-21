module

public import LevelPositive

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology Function FibonacciPrimary FibonacciSort
open FibonacciSpacing.Numeric

theorem dual_compress_one {n : ℕ} (F : Finset (RootIndex n)) (hF : F ⊆ band n true) (b : Bool) {t : RootIndex n → ℕ} {Q : Fin (gridCount n) → Bool}
    {a : Fin (gridCount n) → ℕ}
    (hCap : (band n true).card+gridCount n ≤ jetLength n)
    (ht : ∀ i ∈ F, t i ≤ jetLength n)
    (htD : ∀ i ∈ F, ∀ k ∈ F, t i < jetLength n → t i=t k → i=k)
    (ha : ∀ i, a i ≤ jetLength n)
    (haD : ∀ i k, Q i=Q k → a i < jetLength n → a i=a k → i=k)
    (hCross : ∀ i ∈ F, ∀ k, Q k=b → t i < jetLength n → t i ≠ a k) :
    ∃ A' : Fin (gridCount n) → ℕ,
      (∀ i, A' i ≤ gridCount n) ∧
      (∀ i k, Q i=Q k → A' i < gridCount n → A' i=A' k → i=k) ∧
      (∑ k ∈ univ.filter (fun k => Q k=b), rawSampleScore n k (Q k) (a k)) -
        (∑ i ∈ F,(t i:ℝ)*radial i) +
        (∑ i ∈ F,∑ k ∈ F,min (radial i) (radial k))/2 ≤
      (∑ k ∈ univ.filter (fun k => Q k=b), rawSampleScore n k (Q k) (A' k)) -
        (((univ.filter (fun k => Q k=b)).card):ℝ)*(∑ i ∈ F,radial i) +
        (∑ i ∈ F,radial i)/2 := by
  classical
  let I := RootIndex n ⊕ Fin (gridCount n)
  let A : Finset I := (F).map Embedding.inl
  let S := univ.filter fun i => Q i=b
  let B : Finset I := S.map Embedding.inr
  let d : I → ℕ := Sum.elim t a
  let tie : I → ℕ := fun i => ((Fintype.equivFin I) i:ℕ)
  let w : I → ℝ := Sum.elim radial (sampleWeight n)
  have hAB : Disjoint A B := disjoint_map_inl_map_inr _ _
  have htie : Injective tie := fun i k h => (Fintype.equivFin I).injective (Fin.ext h)
  have hinL (i : RootIndex n) : Sum.inl i ∈ A∪B ↔ i ∈ F := by
    simp [A,B,mem_union,Finset.mem_map,S]
  have hinR (i : Fin (gridCount n)) : Sum.inr i ∈ A∪B ↔ Q i=b := by
    simp [A,B,mem_union,Finset.mem_map,S]
  have hw : ∀ i ∈ A∪B, 0 ≤ w i := by
    intro i _
    cases i with
    | inl i => exact (radial_pos i).le
    | inr i => exact sampleWeight_nonneg n i
  have horder : ∀ i ∈ A, ∀ k ∈ B, w i ≤ w k := by
    intro i hi k hk
    obtain ⟨i,_,rfl⟩ := mem_map.mp hi
    obtain ⟨k,_,rfl⟩ := mem_map.mp hk
    exact (radial_lt_sample i k).le
  have hS : S.card ≤ gridCount n := by
    simpa [S] using card_filter_le (univ : Finset (Fin (gridCount n))) (fun i => Q i=b)
  have hCap' : A.card+B.card ≤ jetLength n := by
    simp only [A,B,card_map]
    exact (Nat.add_le_add (card_le_card hF) hS).trans hCap
  have hD : ∀ i ∈ A∪B, d i ≤ jetLength n := by
    intro i hi
    cases i with
    | inl i => exact ht i ((hinL i).mp hi)
    | inr i => exact ha i
  have hDis : ∀ i ∈ A∪B, ∀ k ∈ A∪B, d i < jetLength n → d i=d k → i=k := by
    intro i hi k hk hd he
    cases i with
    | inl i =>
      cases k with
      | inl k => exact congrArg Sum.inl (htD i ((hinL i).mp hi) k ((hinL k).mp hk) hd he)
      | inr k => exact False.elim (hCross i ((hinL i).mp hi) k ((hinR k).mp hk) hd he)
    | inr i =>
      cases k with
      | inl k =>
        change a i=t k at he
        change a i < jetLength n at hd
        have hd' : t k < jetLength n := he ▸ hd
        exact False.elim (hCross k ((hinL k).mp hk) i ((hinR i).mp hi) hd' he.symm)
      | inr k =>
        exact congrArg Sum.inr (haD i k (((hinR i).mp hi).trans ((hinR k).mp hk).symm) hd he)
  have hp := weighted_coupled_rank hAB htie w hw horder hCap' hD hDis
  let A' (i : Fin (gridCount n)) := if Q i=b then depthRank B d tie (Sum.inr i)
    else min (a i) (gridCount n)
  have hBmem {i : Fin (gridCount n)} (hi : Q i=b) : Sum.inr i ∈ B :=
    mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  refine ⟨A',?_,?_,?_⟩
  · intro i
    by_cases hi : Q i=b
    · have h := (depthRank_lt_card B d tie (hBmem hi)).le
      simp only [B,card_map] at h
      exact (by simpa only [A',hi,ite_true] using h.trans hS)
    · simp [A',hi]
  · intro i k hQ hCap hEq
    by_cases h : Q i=b
    · have hk : Q k=b := hQ ▸ h
      have hh : depthRank B d tie (Sum.inr i) = depthRank B d tie (Sum.inr k) := by
        simpa only [A',h,hk,ite_true] using hEq
      exact Sum.inr.inj (depthRank_injOn htie (hBmem h) (hBmem hk) hh)
    · have hk : Q k≠b := hQ ▸ h
      have hmin : min (a i) (gridCount n) = min (a k) (gridCount n) := by
        simpa [A',h,hk] using hEq
      have hb : min (a i) (gridCount n) < gridCount n := by
        simpa [A',h] using hCap
      have hi' : a i < gridCount n := by omega
      have hk' : a k < gridCount n := by omega
      rw [min_eq_left hi'.le,min_eq_left hk'.le] at hmin
      exact haD i k hQ (hi'.trans_le (by omega)) hmin
  · have hScomp :
        (∑ i ∈ B, (depthRank B d tie i:ℝ)*w i) =
          ∑ i ∈ S, (A' i:ℝ)*sampleWeight n i := by
      change (∑ i ∈ S.map Embedding.inr,(depthRank B d tie i:ℝ)*w i) = _
      rw [sum_map]
      apply sum_congr rfl
      intro i hi
      have h := (mem_filter.mp hi).2
      simp [A',h,w]
    rw [hScomp] at hp
    simp only [A,B,card_map,sum_map] at hp
    change (∑ i ∈ F, ∑ k ∈ F, min (radial i) (radial k))/2 +
      (S.card:ℝ)*(∑ i ∈ F,radial i)+(∑ i ∈ S,(A' i:ℝ)*sampleWeight n i) ≤
        (∑ i ∈ F,(t i:ℝ)*radial i)+(∑ i ∈ S,(a i:ℝ)*sampleWeight n i)+
        (∑ i ∈ F,radial i)/2 at hp
    have hRaw :
        (∑ k ∈ S, rawSampleScore n k (Q k) (a k)) - (∑ k ∈ S, rawSampleScore n k (Q k) (A' k)) =
          (∑ k ∈ S,(A' k:ℝ)*sampleWeight n k) - (∑ k ∈ S,(a k:ℝ)*sampleWeight n k) := by
      rw [← sum_sub_distrib]
      simp_rw [rawSampleScore_change,sub_mul,sum_sub_distrib]
    change (∑ k ∈ S, rawSampleScore n k (Q k) (a k)) - _ + _ ≤
      (∑ k ∈ S, rawSampleScore n k (Q k) (A' k)) - (S.card:ℝ)*_ + _
    linarith only [hRaw,hp]

end FibFrame.Gates
