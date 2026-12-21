module

public import IndexEndWideLabels
public import MassEndWide

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

def indexEndWideJoined (n d : ℕ) (i : IndexCellNumber n) :=
  indexTailJoined n d i ∪ indexEndWideLabels n d i

theorem indexEndWideJoined_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexEndWideJoined n d i ⊆ indexMiddleLabels n d i :=
  Finset.union_subset (indexTailJoined_subset n d i) (indexEndWideLabels_subset n d i)

theorem indexThird_in_endWide (n d : ℕ) (i : IndexCellNumber n) :
    indexThirdLabels n d i ⊆ indexEndWideJoined n d i :=
  fun _ ha => Finset.mem_union.mpr (Or.inl (indexThird_in_tail n d i ha))

theorem indexTailJoined_mode {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (ha : (w,s) ∈ indexTailJoined n d i) :
    (indexCells n i).1 = Mode.eightNeg ∨ (indexCells n i).1 = Mode.sixNeg := by
  rcases Finset.mem_union.mp ha with ha|ha
  · rcases Finset.mem_union.mp ha with ha|ha
    · exact Or.inl (congrArg Prod.fst (indexTwoLabels_conditions ha).1)
    rcases Finset.mem_union.mp ha with ha|ha
    · exact Or.inl (congrArg Prod.fst (oddLabels_mem ha).1)
    · exact Or.inl (congrArg Prod.fst (oddLabels_mem ha).1)
  rcases Finset.mem_union.mp ha with ha|ha
  · exact Or.inr (congrArg Prod.fst (indexTailLabels_conditions ha).1)
  · exact Or.inl (congrArg Prod.fst (indexTailEight_mem_conditions ha).2.2.2.2)

theorem indexEndWideJoined_card (n d : ℕ) (i : IndexCellNumber n) :
    (indexEndWideJoined n d i).card =
      (indexTailJoined n d i).card + (indexEndWideLabels n d i).card := by
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  rintro ⟨w,s⟩ ha hb
  have he : (indexCells n i).1 = Mode.oneNeg :=
    congrArg Prod.fst (indexEndWideLabels_conditions hb).1
  have hm := indexTailJoined_mode ha
  simp [he] at hm

def indexEndWideAllCount (n d : ℕ) := indexMiddleCount n d + (∑ i, (indexEndWideJoined n d i).card) +
  ∑ i, (indexThirdLabels n d i).card

theorem indexEndWideAllCount_lower (n d : ℕ) (hd : 400 < d) :
    endOneWeight n d - 218 ≤ (indexEndWideAllCount n d:ℝ) := by
  have h₀ := indexTailAllCount_lower n d hd
  have h₁ := indexEndWideCount_lower n d hd
  have he : indexEndWideAllCount n d = indexTailAllCount n d +
      (∑ i, (indexEndWideLabels n d i).card) := by
    unfold indexEndWideAllCount indexTailAllCount
    simp_rw [indexEndWideJoined_card,Finset.sum_add_distrib]
    ac_rfl
  rw [he,Nat.cast_add,endOneWeight]
  linarith only [h₀,h₁]

end FibFrame.Gates
