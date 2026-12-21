module

public import GateRange

@[expose] public section

/- Removing the exposed end of each progression costs at most 16
radii in each family and one sample. This loss is independent of n. -/
set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciPrimary Finset
namespace FibFrame.Gates
abbrev Label (n : ℕ) := (cells n : Type) ⊕ Fin (gridCount n)
abbrev Flag (n : ℕ) := Option (Label n)
variable {n : ℕ}

def retained : Label n → Prop
  | .inl b => continues b.val.1 b.val.2 ∧ (b.val.1,next b.val.1 b.val.2) ∈ cells n
  | .inr j => j.val+1 < gridCount n

open Classical in
def kept (n : ℕ) : Finset (Label n) := univ.filter retained

theorem mem_kept {i : Label n} : i ∈ kept n ↔ retained i := by
  classical
  simp [kept]

def edgeIndex (n : ℕ) (b : Cell) : ℕ := if b.1.positive then cap n b.1 - b.2 else b.2-1

theorem edge_small {b : (cells n : Type)} (h : Sum.inl b ∉ kept n) :
    edgeIndex n b.val < 16 := by
  obtain ⟨ha,hl⟩ := mem_cells.mp b.property
  have hs := (slope_range b.val.1).2
  by_contra! hr
  apply h
  rw [mem_kept,retained,mem_cells]
  have hc : continues b.val.1 b.val.2 := by
    unfold continues
    unfold edgeIndex at hr
    split at hr
    · exact Or.inl (by assumption)
    · exact Or.inr (by omega)
  refine ⟨hc,next_allowed ha hc,?_⟩
  simp only [next,edgeIndex] at hr ⊢
  split_ifs at * <;> omega

def edgeMap : Label n → Option (Mode × ℕ)
  | .inl b => some (b.val.1,edgeIndex n b.val)
  | .inr _ => none

theorem edge_injective : Set.InjOn (edgeMap (n := n)) (↑(univ \ kept n) : Set (Label n)) := by
  rintro (a|i) ha (b|j) hb he
  · obtain ⟨xa,ya⟩ := mem_cells.mp a.property
    obtain ⟨xb,yb⟩ := mem_cells.mp b.property
    obtain ⟨hm,hr⟩ := Prod.mk.inj (Option.some.inj he)
    congr 1
    apply Subtype.ext
    apply Prod.ext hm
    change edgeIndex n a.val = edgeIndex n b.val at hr
    change a.val.1 = b.val.1 at hm
    rw [hm] at ya
    unfold edgeIndex at hr
    rw [hm] at hr
    have x₁ := xa.1
    have x₂ := xb.1
    split at hr <;> omega
  · cases he
  · cases he
  · have hi := (mem_sdiff.mp ha).2
    have hj := (mem_sdiff.mp hb).2
    rw [mem_kept,retained] at hi hj
    congr 1
    exact Fin.ext (by omega)

theorem edge_card (n : ℕ) : (univ \ kept n).card ≤ 129 := by
  let t : Finset (Option (Mode × ℕ)) := insertNone (univ ×ˢ range 16)
  have ht : t.card = 129 := by simp [t,card_modes]
  rw [← ht]
  apply card_le_card_of_injOn edgeMap _ edge_injective
  rintro (b|i) hx
  · simp [edgeMap,t,edge_small (mem_sdiff.mp hx).2]
  · simp [edgeMap,t]

def weight : Label n → ℕ
  | .inl b => degree b.val.1 b.val.2
  | .inr _ => 1

theorem weight_le (i : Label n) : weight i ≤ 16 := by
  cases i with
  | inl b => exact (steps b.val.1 b.val.2).2.2.2.1
  | inr j => exact Nat.le_succ_of_le (by decide : 1 ≤ 15)

def lost : ℕ := 2064
theorem retained_weight (n : ℕ) : ∑ i : Label n, weight i ≤ (∑ i ∈ kept n, weight i) + lost := by
  have h : ∑ i ∈ univ \ kept n, weight i ≤ (univ \ kept n).card*16 :=
    sum_le_card_nsmul _ _ _ (fun i _ => weight_le i)
  have h' := edge_card n
  have he := sum_sdiff (subset_univ (kept n)) (f := weight)
  unfold lost
  omega

end FibFrame.Gates
