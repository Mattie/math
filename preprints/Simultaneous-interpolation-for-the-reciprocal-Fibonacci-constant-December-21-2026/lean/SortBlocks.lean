module

public import SortExchange
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

noncomputable section
namespace FibonacciSort
open Finset

def typeCount {N : ℕ} (T : Fin N → Bool) := (univ.filter fun i => T i = true).card

def laterCount {N : ℕ} (T : Fin N → Bool) (i : Fin N) :=
  (univ.filter fun j => i < j ∧ T j = T i).card

theorem typeCount_perm {N : ℕ} (T : Fin N → Bool) (σ : Equiv.Perm (Fin N)) :
    typeCount (T ∘ σ) = typeCount T := by
  unfold typeCount
  rw [← card_map σ.toEmbedding, map_filter]
  simp

theorem monotone_bool_threshold {N : ℕ} {T : Fin N → Bool} (hT : Monotone T) :
    ∃ l ≤ N, ∀ i : Fin N, T i = decide (l ≤ (i:ℕ)) := by
  classical
  let S := univ.filter fun i => T i = true
  by_cases hn : S.Nonempty
  · let l := S.min' hn
    have hm : l ∈ S := min'_mem S hn
    have hl : T l = true := (mem_filter.mp hm).2
    refine ⟨(l:ℕ),l.isLt.le,?_⟩
    intro i
    by_cases hi : (l:ℕ) ≤ (i:ℕ)
    · have h := hT (show l ≤ i from hi)
      rw [hl] at h
      cases he : T i
      · exact False.elim ((by decide : ¬ true ≤ false) (he ▸ h))
      · simp [hi]
    · have h : T i ≠ true := fun h =>
        hi (show l ≤ i from min'_le S i (mem_filter.mpr ⟨mem_univ i,h⟩))
      cases hi' : T i <;> simp_all
  · refine ⟨N,le_rfl,?_⟩
    intro i
    have hi : ¬N ≤ (i:ℕ) := i.isLt.not_ge
    have h : T i ≠ true := fun ht => hn ⟨i,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
    cases hi' : T i <;> simp_all

theorem typeCount_threshold {N l : ℕ} {T : Fin N → Bool}
    (hT : ∀ i : Fin N, T i = decide (l ≤ (i:ℕ))) (hl : l ≤ N) :
    typeCount T = N-l := by
  unfold typeCount
  simp_rw [hT,decide_eq_true_eq]
  by_cases h : l < N
  · have he : (univ.filter fun i : Fin N => l ≤ (i:ℕ)) = Ici (⟨l,h⟩ : Fin N) := by
      ext i
      simp [Fin.le_def]
    rw [he,Fin.card_Ici]
  · have hs : (univ.filter fun i : Fin N => l ≤ (i:ℕ)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h' := (mem_filter.mp hi).2
      have := i.isLt
      omega
    rw [hs,card_empty]
    omega

theorem laterCount_threshold {N l : ℕ} {T : Fin N → Bool}
    (hT : ∀ i : Fin N, T i = decide (l ≤ (i:ℕ))) (hl : l ≤ N) (i : Fin N) :
    laterCount T i = if l ≤ (i:ℕ) then N-1-(i:ℕ) else l-1-(i:ℕ) := by
  unfold laterCount
  by_cases hi : l ≤ (i:ℕ)
  · have hs : (univ.filter fun j => i < j ∧ T j = T i) = Ioi i := by
      ext j
      by_cases hj : i < j
      · have hj' : l ≤ (j:ℕ) := hi.trans (show (i:ℕ) ≤ j from hj.le)
        simp [hj,hT,hi,hj']
      · simp [hj]
    rw [hs,Fin.card_Ioi,ite_eq_left hi]
  · rw [ite_eq_right hi]
    by_cases h : l < N
    · have hs : (univ.filter fun j => i < j ∧ T j = T i) = Ioo i (⟨l,h⟩ : Fin N) := by
        ext j
        simp only [mem_filter,mem_univ,true_and,hT,hi,decide_false,decide_eq_false_iff_not,
          mem_Ioo,not_le]
        rfl
      rw [hs,Fin.card_Ioo,Fin.val_mk]
      omega
    · have he : l=N := by omega
      subst l
      have hs : (univ.filter fun j => i < j ∧ T j = T i) = Ioi i := by
        ext j
        have hj : ¬N ≤ (j:ℕ) := j.isLt.not_ge
        simp [hT,hi]
      rw [hs,Fin.card_Ioi]

def weightedBlocks (H E j G δ : ℝ) (k l : ℕ) : ℝ :=
  (∑ i ∈ range k, δ*sampleScore H E j (G-2*(i:ℝ)*δ) true ((i:ℝ)*δ)) +
    ∑ i ∈ range l, δ*sampleScore H E j (G-2*(k:ℝ)*δ-2*(i:ℝ)*δ) false ((i:ℝ)*δ)

theorem sum_monotone_types {N : ℕ} (H E j G δ : ℝ) {T : Fin N → Bool} (hT : Monotone T) :
    (∑ i : Fin N,
      δ*sampleScore H E j (G-2*((N-1-(i:ℕ):ℕ):ℝ)*δ) (T i) ((laterCount T i:ℝ)*δ)) =
      weightedBlocks H E j G δ (typeCount T) (N-typeCount T) := by
  obtain ⟨l,hl,hL⟩ := monotone_bool_threshold hT
  let k := N-l
  have hK : typeCount T = k := typeCount_threshold hL hl
  have hlk : l+k=N := by omega
  have hNl : N-k=l := by omega
  rw [hK,hNl]
  simp_rw [laterCount_threshold hL hl,hL]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => δ*sampleScore H E j
    (G-2*((N-1-i:ℕ):ℝ)*δ) (decide (l ≤ i))
    (((if l ≤ i then N-1-i else l-1-i:ℕ):ℝ)*δ))]
  have hh (F : ℕ → ℝ) : (∑ i ∈ range N,F i) =
      (∑ i ∈ range l,F i)+(∑ i ∈ range k,F (l+i)) := by
    rw [← sum_range_add,hlk]
  rw [hh]
  have hFalse : (∑ i ∈ range l, δ*sampleScore H E j
      (G-2*((N-1-i:ℕ):ℝ)*δ) (decide (l ≤ i))
      (((if l ≤ i then N-1-i else l-1-i:ℕ):ℝ)*δ)) =
      ∑ i ∈ range l, δ*sampleScore H E j (G-2*(k:ℝ)*δ-2*(i:ℝ)*δ) false ((i:ℝ)*δ) := by
    rw [← sum_range_reflect (fun i => δ*sampleScore H E j
      (G-2*(k:ℝ)*δ-2*(i:ℝ)*δ) false ((i:ℝ)*δ)) l]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : N-1-i = k+(l-1-i) := by omega
    have ht : G-2*((N-1-i:ℕ):ℝ)*δ = G-2*(k:ℝ)*δ-2*((l-1-i:ℕ):ℝ)*δ := by
      rw [he,Nat.cast_add]
      ring
    simp only [hi'.not_ge,decide_false,ite_false,ht]
  have hTrue : (∑ i ∈ range k, δ*sampleScore H E j
      (G-2*((N-1-(l+i):ℕ):ℝ)*δ) (decide (l ≤ l+i))
      (((if l ≤ l+i then N-1-(l+i) else l-1-(l+i):ℕ):ℝ)*δ)) =
      ∑ i ∈ range k, δ*sampleScore H E j (G-2*(i:ℝ)*δ) true ((i:ℝ)*δ) := by
    rw [← sum_range_reflect (fun i => δ*sampleScore H E j (G-2*(i:ℝ)*δ) true ((i:ℝ)*δ)) k]
    apply sum_congr rfl
    intro i hi
    have he : N-1-(l+i)=k-1-i := by omega
    simp [he,Nat.sub_right_comm]
  rw [hFalse,hTrue,weightedBlocks,add_comm]

end FibonacciSort
