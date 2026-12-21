module

public import IndexEndWideMerge
public import IndexEndTripleCount
public import IndexFrontLateCount
public import IndexFrontDoubleCount
public import MassWide

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

theorem indexMiddle_not_two {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a ∈ indexMiddleLabels n d i) : (indexCells n i).1 ≠ Mode.twoPos := by
  rcases Finset.mem_union.mp ha with ha|ha
  · rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨f,t,s,_,_,hi,_⟩ := mem_indexLabels.mp ha
      rw [hi,IndexFamily.chargeCell]
      split <;> cases f <;> simp [IndexFamily.negCell,IndexFamily.posCell,IndexFamily.negMode,IndexFamily.posMode]
    · obtain ⟨u,t,s,_,hi,_⟩ := mem_indexPlusLabels.mp ha
      rw [hi]
      exact (by decide : Mode.sixPos ≠ Mode.twoPos)
  · obtain ⟨u,t,s,_,_,hi,_⟩ := mem_indexPlusMiddleLabels.mp ha
    rw [hi]
    exact (by decide : Mode.eightNeg ≠ Mode.twoPos)

def indexFrontFirst (n d : ℕ) (i : IndexCellNumber n) :=
  indexMiddleLabels n d i ∪ indexFrontLateLabels n d i

def indexFrontSecond (n d : ℕ) (i : IndexCellNumber n) :=
  indexEndWideJoined n d i ∪ indexFrontDoubleLabels n d i

theorem indexFrontSecond_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexFrontSecond n d i ⊆ indexFrontFirst n d i :=
  Finset.union_subset_union (indexEndWideJoined_subset n d i)
    ((indexFrontDoubleLabels_subset n d i).trans (indexFrontLateLabels_contains_first n d i))

def indexFrontThird (n d : ℕ) (i : IndexCellNumber n) :=
  indexThirdLabels n d i ∪ indexEndTripleLabels n d i

theorem indexThird_in_front (n d : ℕ) (i : IndexCellNumber n) :
    indexFrontThird n d i ⊆ indexFrontSecond n d i := by
  intro a ha
  refine Finset.mem_union.mpr (Or.inl ?_)
  rcases Finset.mem_union.mp ha with ha|ha
  · exact indexThird_in_endWide n d i ha
  · exact Finset.mem_union.mpr (Or.inr (indexEndTripleLabels_subset n d i ha))

theorem indexFrontThird_card (n d : ℕ) (i : IndexCellNumber n) :
    (indexFrontThird n d i).card = (indexThirdLabels n d i).card + (indexEndTripleLabels n d i).card := by
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  rintro ⟨w,s⟩ ha hb
  have h₀ := indexTailJoined_mode (indexThird_in_tail n d i ha)
  have he : (indexCells n i).1 = Mode.oneNeg :=
    congrArg Prod.fst (indexEndTripleLabels_conditions hb).2.2
  simp [he] at h₀

theorem indexFrontFirst_charged {p e d n : ℕ} (h : IndexRootParameters p e d)
    (hp : ¬ p ∣ indexPivotData.c.natAbs) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexFrontFirst n d i) :
    IndexCharged (indexCells n) i p e d a := by
  rcases Finset.mem_union.mp ha with ha|ha
  · exact indexMiddleLabels_charged h indexPivotData hp hd i a ha
  · exact indexFrontLateLabels_charged h hd i a ha

theorem indexFrontFirst_separated {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexFrontFirst n d i) (hb : b ∈ indexFrontFirst n d i)
    (hne : a ≠ b) : indexLabelSeparated d a b := by
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact indexMiddleLabels_separated hd i a b ha hb hne
  · exact (indexMiddle_not_two ha (indexFrontLateLabels_mode hb)).elim
  · exact (indexMiddle_not_two hb (indexFrontLateLabels_mode ha)).elim
  · exact indexFrontLateLabels_separated i a b ha hb hne

theorem indexFrontFirst_card (n d : ℕ) (i : IndexCellNumber n) :
    (indexFrontFirst n d i).card = (indexMiddleLabels n d i).card + (indexFrontLateLabels n d i).card := by
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  exact fun _ ha hb => indexMiddle_not_two ha (indexFrontLateLabels_mode hb)

theorem indexFrontSecond_card (n d : ℕ) (i : IndexCellNumber n) :
    (indexFrontSecond n d i).card = (indexEndWideJoined n d i).card + (indexFrontDoubleLabels n d i).card := by
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  exact fun _ ha hb => indexMiddle_not_two (indexEndWideJoined_subset n d i ha)
    (indexFrontTwoLabels_mode (indexFrontDoubleLabels_subset n d i hb))

def indexFrontAllCount (n d : ℕ) := (∑ i, (indexFrontFirst n d i).card) +
  (∑ i, (indexFrontSecond n d i).card) + ∑ i, (indexFrontThird n d i).card

theorem indexFrontAllCount_lower (n d : ℕ) (hd : 400 < d) :
    wideWeight n d - 232 ≤ (indexFrontAllCount n d:ℝ) := by
  have h₀ := indexEndWideAllCount_lower n d hd
  have h₁ := indexFrontLateCount_lower n d
  have h₂ := indexFrontDoubleCount_lower n d
  have h₃ := indexEndTripleCount_lower n d hd
  simp only [Rat.cast_sub] at h₁ h₂
  have he : indexFrontAllCount n d = indexEndWideAllCount n d +
      indexFrontLateCount n d + indexFrontDoubleCount n d + (∑ i, (indexEndTripleLabels n d i).card) := by
    unfold indexFrontAllCount indexEndWideAllCount indexMiddleCount indexFrontLateCount indexFrontDoubleCount
    simp_rw [indexFrontFirst_card,indexFrontSecond_card,indexFrontThird_card,Finset.sum_add_distrib]
    ac_rfl
  rw [he,Nat.cast_add,Nat.cast_add,Nat.cast_add,wideWeight,frontTwoWeight]
  linarith only [h₀,h₁,h₂,h₃]

end FibFrame.Gates
