module

public import IndexSharedPeriodFullLabels
public import MassShared

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

def indexSharedFirst (n d : ℕ) (i : IndexCellNumber n) :=
  indexSharedSixFullLabels n d i ∪ indexFrontFirst n d i

theorem indexSharedFirst_charged {p e d n : ℕ} (h : IndexRootParameters p e d)
    (he : e = (Nat.fib d).factorization p)
    (hp : ¬ p ∣ indexPivotData.c.natAbs) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexSharedFirst n d i) :
    IndexCharged (indexCells n) i p e d a := by
  rcases Finset.mem_union.mp ha with ha|ha
  · exact indexSharedSixFullLabels_charged h he indexPivotData hp hd i a ha
  · exact indexFrontFirst_charged h hp hd i a ha

theorem indexSharedFirst_separated {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexSharedFirst n d i) (hb : b ∈ indexSharedFirst n d i)
    (hne : a ≠ b) : indexLabelSeparated d a b := by
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact indexSharedSixFullLabels_separated i a b ha hb hne
  · exact Or.inl (indexSharedSixFullLabels_front hd i a b ha hb)
  · left
    intro hab
    apply indexSharedSixFullLabels_front hd i b a hb ha
    rw [← neg_sub]
    exact dvd_neg.mpr hab
  · exact indexFrontFirst_separated hd i a b ha hb hne

theorem indexSharedSecond_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexFrontSecond n d i ⊆ indexSharedFirst n d i :=
  fun _ ha => Finset.mem_union.mpr (Or.inr (indexFrontSecond_subset n d i ha))

def indexSharedAllCount (n d : ℕ) := (∑ i, (indexSharedFirst n d i).card) +
  (∑ i, (indexFrontSecond n d i).card) + ∑ i, (indexFrontThird n d i).card

theorem indexSharedAllCount_lower (n d : ℕ) (hd : 400 < d) :
    sharedWeight n d - 236 ≤ (indexSharedAllCount n d:ℝ) := by
  have hf := indexFrontAllCount_lower n d hd
  have hg := indexSharedSixFullCount_lower n d
  have hd' : 0 < d := by omega
  have hh (i : IndexCellNumber n) : (indexSharedFirst n d i).card =
      (indexSharedSixFullLabels n d i).card+(indexFrontFirst n d i).card :=
    Finset.card_union_of_disjoint (indexSharedSixFullLabels_front_disjoint hd' i)
  have he : indexSharedAllCount n d =
      (∑ i, (indexSharedSixFullLabels n d i).card) + indexFrontAllCount n d := by
    unfold indexSharedAllCount indexFrontAllCount
    simp_rw [hh,Finset.sum_add_distrib]
    ac_rfl
  rw [he,Nat.cast_add,sharedWeight]
  linarith only [hf,hg]

end FibFrame.Gates
