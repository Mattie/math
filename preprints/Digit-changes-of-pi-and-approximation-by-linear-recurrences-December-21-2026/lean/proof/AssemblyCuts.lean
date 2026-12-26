import AssemblyHeight
import Mathlib.Data.Fin.Tuple.Sort

/-! Cutting the digit word after the prescribed occurrences. -/
namespace PiClose
open PiExchange Real Finset

/-- An edge with neither endpoint marked must be constant. -/
def Covers (b N : ℕ) (E : Finset ℕ) : Prop :=
  ∀ i, i + 1 < N → i ∉ E → i + 1 ∉ E → digit b i = digit b (i + 1)

/-- A partition of a tail into blocks. Only the final digit in each block
may differ, so the same estimate works after cutting at each occurrence
of a bit, with no loss of a factor two. -/
structure Blocks (b X N : ℕ) where
  size : ℕ
  start : Fin size → ℕ
  stop : Fin size → ℕ
  lower : ∀ i, X ≤ start i
  longer : ∀ i, start i < stop i
  sep : ∀ i j, i < j → stop i ≤ start j
  constant : ∀ i k, k < stop i - start i - 2 →
    digit b (start i + k) = digit b (start i + 1 + k)
  length : ∑ i, (log (stop i) - log (start i)) = log N - log X

theorem blocks_of_covers {b X N : ℕ} {E : Finset ℕ} (hx : X < N) (hE : Covers b N E) :
    ∃ B : Blocks b X N, B.size ≤ E.card + 1 := by
  classical
  let U := (E.image Nat.succ).filter fun i => X < i ∧ i < N
  let S := insert X (insert N U)
  have sc : S.card ≤ E.card + 2 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_filter_le _ _).trans card_image_le) 1)) 1)
  have xm : X ∈ S := mem_insert_self _ _
  have nm : N ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  let m := S.card - 1
  have hm : S.card = m+1 := by
    have : 0 < S.card := card_pos.mpr ⟨X,xm⟩
    unfold m; omega
  let t := S.orderEmbOfFin hm
  have cover (i : ℕ) (hi : i ∈ S) : ∃ k, t k = i :=
    show i ∈ Set.range t from by rw [show Set.range t = ↑S from S.range_orderEmbOfFin hm]; exact hi
  have inside (i : Fin (m+1)) : X ≤ t i ∧ t i ≤ N := by
    have h : t i ∈ S := S.orderEmbOfFin_mem hm i
    simp only [S,U,mem_insert,mem_filter] at h
    omega
  have hx0 : t 0 = X := by
    obtain ⟨k,hk⟩ := cover X xm
    exact le_antisymm ((t.monotone (Fin.zero_le k)).trans_eq hk) (inside _).1
  have hn0 : t (Fin.last m) = N := by
    obtain ⟨k,hk⟩ := cover N nm
    exact le_antisymm (inside _).2 (hk.symm.trans_le (t.monotone (Fin.le_last k)))
  have no (i : Fin m) (j : ℕ) (lo : t i.castSucc ≤ j) (hi : j+1 < t i.succ) : j ∉ E := by
    intro hj
    have hj' : j+1 ∈ U := mem_filter.mpr ⟨mem_image_of_mem Nat.succ hj,
      by have := (inside i.castSucc).1; omega,hi.trans_le (inside _).2⟩
    obtain ⟨k,hk⟩ := cover _ (mem_insert_of_mem (mem_insert_of_mem hj'))
    have hl : i.castSucc < k := t.lt_iff_lt.mp (by rw [hk]; exact Nat.lt_succ_of_le lo)
    have hu : k < i.succ := t.lt_iff_lt.mp (by rw [hk]; exact hi)
    change i.val < k.val at hl
    change k.val < i.val+1 at hu
    omega
  have const (i : Fin m) (k : ℕ) (h : k < t i.succ - t i.castSucc - 2) :
      digit b (t i.castSucc + k) = digit b (t i.castSucc + 1 + k) := by
    rw [show t i.castSucc + 1 + k = t i.castSucc + k + 1 by omega]
    have := (inside i.succ).2
    exact hE _ (by omega) (no i _ (by omega) (by omega)) (no i _ (by omega) (by omega))
  have length : ∑ i : Fin m, (log (t i.succ) - log (t i.castSucc)) = log N - log X := by
    have e := Fin.sum_univ_succ (fun i => log (t i))
    rw [Fin.sum_univ_castSucc, hx0, hn0] at e
    rw [sum_sub_distrib]
    linarith
  exact ⟨⟨m, fun i => t i.castSucc,fun i => t i.succ,fun i => (inside _).1,
     fun i => t.strictMono Fin.castSucc_lt_succ,
     fun i j hij => t.monotone (show i.succ ≤ j.castSucc from hij),
     const,length⟩, by change m ≤ E.card + 1; omega⟩

theorem changes_cover (b N : ℕ) :
    Covers b N ((range (N-1)).filter fun i => digit b i ≠ digit b (i+1)) := by
  intro i hi he _
  by_contra h
  exact he (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)

theorem bit_cover (N d : ℕ) (hd : d < 2) :
    Covers 2 N ((range N).filter fun i => digit 2 i = d) := by
  intro i hi he hf
  have ne : digit 2 i ≠ d := fun e => he (mem_filter.mpr ⟨mem_range.mpr (by omega), e⟩)
  have ne' : digit 2 (i+1) ≠ d := fun e => hf (mem_filter.mpr ⟨mem_range.mpr hi,e⟩)
  have bd (j : ℕ) : digit 2 j < 2 := Nat.mod_lt _ (by decide)
  have := bd i
  have := bd (i+1)
  omega

#print axioms blocks_of_covers
end PiClose
