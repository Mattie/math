module

public import IndexTailCount
public import IndexTailEightCount
public import IndexThirdCount
public import MassEightTail

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

def indexTailJoined (n d : ℕ) (i : IndexCellNumber n) :=
  indexThreeLabels n d i ∪ (indexTailLabels n d i ∪ indexTailEightLabels n d i)

theorem indexTailJoined_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexTailJoined n d i ⊆ indexMiddleLabels n d i :=
  Finset.union_subset (indexThreeLabels_subset n d i)
    (Finset.union_subset (indexTailLabels_subset n d i) (indexTailEightLabels_subset n d i))

theorem indexThird_in_tail (n d : ℕ) (i : IndexCellNumber n) :
    indexThirdLabels n d i ⊆ indexTailJoined n d i :=
  fun _ ha => Finset.mem_union.mpr (Or.inl (indexThirdLabels_subset n d i ha))

theorem indexTailJoined_card {n d : ℕ} (hd : 400 < d) (i : IndexCellNumber n) :
    (indexTailJoined n d i).card = (indexThreeLabels n d i).card +
      ((indexTailLabels n d i).card + (indexTailEightLabels n d i).card) := by
  have h₀ : Disjoint (indexThreeLabels n d i) (indexTailLabels n d i ∪ indexTailEightLabels n d i) := by
    rw [Finset.disjoint_left]
    rintro ⟨w,s⟩ ha hb
    rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨hi,_,_,hr,_⟩ := indexTwoLabels_conditions ha
      rcases Finset.mem_union.mp hb with hb|hb
      · have hR := congrArg Prod.fst (hi.symm.trans (indexTailLabels_conditions hb).1)
        change Mode.eightNeg = Mode.sixNeg at hR
        contradiction
      · obtain ⟨_,_,_,_,hi'⟩ := indexTailEight_mem_conditions hb
        have hR := congrArg Prod.snd (hi.symm.trans hi')
        change (2*(d:ℤ)-4*w).toNat = (6*(d:ℤ)-4*w).toNat at hR
        omega
    · have ho : w%2=1 := (Finset.mem_union.mp ha).elim (fun h => (oddLabels_mem h).2.1)
        (fun h => (oddLabels_mem h).2.1)
      rcases Finset.mem_union.mp hb with hb|hb
      · obtain ⟨_,_,hw,_⟩ := indexTailLabels_conditions hb
        omega
      · have hh := (indexTailEight_mem_conditions hb).1
        unfold indexTailEightCountPhase at hh
        omega
  have h₁ : Disjoint (indexTailLabels n d i) (indexTailEightLabels n d i) := by
    rw [Finset.disjoint_left]
    rintro ⟨w,s⟩ ha hb
    obtain ⟨_,_,_,_,hi'⟩ := indexTailEight_mem_conditions hb
    have hR := congrArg Prod.fst ((indexTailLabels_conditions ha).1.symm.trans hi')
    change Mode.sixNeg = Mode.eightNeg at hR
    contradiction
  rw [indexTailJoined,Finset.card_union_of_disjoint h₀,Finset.card_union_of_disjoint h₁]

def indexTailAllCount (n d : ℕ) := indexMiddleCount n d + (∑ i, (indexTailJoined n d i).card) +
  ∑ i, (indexThirdLabels n d i).card

theorem indexTailAllCount_lower (n d : ℕ) (hd : 400 < d) :
    eightTailWeight n d - 200 ≤ (indexTailAllCount n d:ℝ) := by
  have h₀ := indexThirdCount_lower n d hd
  have h₁ := indexTailCount_lower n d hd
  have h₂ := indexTailEightCount_lower n d (by omega)
  have he : indexTailAllCount n d = indexThirdCount n d +
      (∑ i, (indexTailLabels n d i).card) + indexTailEightCount n d := by
    unfold indexTailAllCount indexThirdCount indexThreeCount indexTailEightCount
    simp_rw [indexTailJoined_card hd,Finset.sum_add_distrib]
    ac_rfl
  rw [he,Nat.cast_add,Nat.cast_add,eightTailWeight,sixTailWeight]
  linarith only [h₀,h₁,h₂]

end FibFrame.Gates
