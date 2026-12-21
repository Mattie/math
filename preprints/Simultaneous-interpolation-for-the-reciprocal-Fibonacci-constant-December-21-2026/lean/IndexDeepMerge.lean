module

public import IndexDeepFirst
public import IndexLateEightFarMass
public import IndexDeepSixCount
public import IndexLastLabelsCount
public import MassDeepSix
public import MassLast

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

def indexDeepSecond (n d : ℕ) (i : IndexCellNumber n) :=
  (indexFrontSecond n d i ∪ indexLateEightFarOtherLabels n d i) ∪ indexLastSecondLabels n d i

def indexDeepThird (n d : ℕ) (i : IndexCellNumber n) :=
  ((indexFrontThird n d i ∪ indexLateEightFarCleanLabels n d i) ∪ indexDeepSixLabels n d i) ∪
    indexLastThirdLabels n d i

theorem indexDeepSecond_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexDeepSecond n d i ⊆ indexDeepFirst n d i := by
  have hFront : indexFrontFirst n d i ⊆ indexDeepFirst n d i :=
    fun _ ha => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ha)))
  exact Finset.union_subset
    (Finset.union_subset ((indexFrontSecond_subset n d i).trans hFront) (indexLateEightFarOther_deepFirst n d i))
    ((indexLastSecondLabels_subset n d i).trans hFront)

theorem indexDeepThird_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexDeepThird n d i ⊆ indexDeepSecond n d i := by
  have hFront : indexFrontSecond n d i ⊆ indexDeepSecond n d i :=
    fun _ ha => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha)))
  have hLast : indexLastSecondLabels n d i ⊆ indexDeepSecond n d i :=
    fun _ ha => Finset.mem_union.mpr (Or.inr ha)
  exact Finset.union_subset
    (Finset.union_subset (Finset.union_subset ((indexThird_in_front n d i).trans hFront)
      ((indexLateEightFarClean_frontSecond n d i).trans hFront)) ((indexDeepSix_in_frontSecond n d i).trans hFront))
    ((indexLastThirdLabels_subset n d i).trans (Finset.union_subset hFront hLast))

theorem indexDeepFourth_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexLastFourthLabels n d i ⊆ indexDeepThird n d i :=
  fun _ ha => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (indexLastFourthLabels_subset n d i ha))))))

private theorem indexDeep_disjoint_modes {n : ℕ} {i : IndexCellNumber n} {A B : Finset IndexLabel}
    {m k : Mode} (hne : m ≠ k)
    (hA : ∀ a ∈ A, (indexCells n i).1=m) (hB : ∀ b ∈ B, (indexCells n i).1=k) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro a ha hb
  exact hne ((hA a ha).symm.trans (hB a hb))

theorem indexDeepSecond_card (n d : ℕ) (hd : 400 < d) (i : IndexCellNumber n) :
    (indexDeepSecond n d i).card =
      (indexFrontSecond n d i).card+(indexLateEightFarOtherLabels n d i).card+
        (indexLastSecondLabels n d i).card := by
  have hOld : Disjoint (indexFrontSecond n d i) (indexLateEightFarOtherLabels n d i) :=
    (indexLateEightFarOther_disjoint_second n d hd i).symm
  have hFarLast : Disjoint (indexLateEightFarOtherLabels n d i) (indexLastSecondLabels n d i) :=
    indexDeep_disjoint_modes (i:=i) (m:=.eightNeg) (k:=.oneNeg) (by decide)
      (fun _ h => indexLateEightFarOtherLabels_mode h) (fun _ h => indexLastSecondLabels_mode h)
  have hLast : Disjoint (indexFrontSecond n d i ∪ indexLateEightFarOtherLabels n d i)
      (indexLastSecondLabels n d i) :=
    Finset.disjoint_union_left.mpr ⟨(indexLastSecondLabels_disjoint n d i).symm,hFarLast⟩
  rw [indexDeepSecond,Finset.card_union_of_disjoint hLast,Finset.card_union_of_disjoint hOld]

theorem indexDeepThird_card (n d : ℕ) (i : IndexCellNumber n) :
    (indexDeepThird n d i).card =
      (indexFrontThird n d i).card+(indexLateEightFarCleanLabels n d i).card+
        (indexDeepSixLabels n d i).card+(indexLastThirdLabels n d i).card := by
  have hOld : Disjoint (indexFrontThird n d i) (indexLateEightFarCleanLabels n d i) :=
    (indexLateEightFarClean_disjoint_third n d i).symm
  have hFarSix : Disjoint (indexLateEightFarCleanLabels n d i) (indexDeepSixLabels n d i) :=
    indexDeep_disjoint_modes (i:=i) (m:=.eightNeg) (k:=.sixNeg) (by decide)
      (fun _ h => indexLateEightFarCleanLabels_mode h) (fun _ h => indexDeepSixLabels_mode h)
  have hSix : Disjoint (indexFrontThird n d i ∪ indexLateEightFarCleanLabels n d i)
      (indexDeepSixLabels n d i) :=
    Finset.disjoint_union_left.mpr ⟨(indexDeepSix_disjoint_frontThird n d i).symm,hFarSix⟩
  have hFarLast : Disjoint (indexLateEightFarCleanLabels n d i) (indexLastThirdLabels n d i) :=
    indexDeep_disjoint_modes (i:=i) (m:=.eightNeg) (k:=.oneNeg) (by decide)
      (fun _ h => indexLateEightFarCleanLabels_mode h) (fun _ h => indexLastThirdLabels_mode h)
  have hSixLast : Disjoint (indexDeepSixLabels n d i) (indexLastThirdLabels n d i) :=
    indexDeep_disjoint_modes (i:=i) (m:=.sixNeg) (k:=.oneNeg) (by decide)
      (fun _ h => indexDeepSixLabels_mode h) (fun _ h => indexLastThirdLabels_mode h)
  have hLast : Disjoint ((indexFrontThird n d i ∪ indexLateEightFarCleanLabels n d i) ∪ indexDeepSixLabels n d i)
      (indexLastThirdLabels n d i) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨(indexLastThirdLabels_disjoint n d i).symm,hFarLast⟩,hSixLast⟩
  rw [indexDeepThird,Finset.card_union_of_disjoint hLast,Finset.card_union_of_disjoint hSix,
    Finset.card_union_of_disjoint hOld]

def indexDeepAllCount (n d : ℕ) : ℕ :=
  (∑ i,(indexDeepFirst n d i).card) + (∑ i,(indexDeepSecond n d i).card) +
    (∑ i,(indexDeepThird n d i).card) + ∑ i,(indexLastFourthLabels n d i).card

theorem indexDeepAllCount_lower (n d : ℕ) (hd : 400 < d) :
    lateEightFarWeight n d + deepSixWeight n d + lastWeight n d - 274 ≤ (indexDeepAllCount n d:ℝ) := by
  have hd' : 0 < d := by omega
  have hShared := indexSharedAllCount_lower n d hd
  have hLate := indexLateEightCount_lower n d hd'
  have hOther := indexLateEightFarOther_count_lower n d hd'
  have hClean := indexLateEightFarClean_count_lower n d hd'
  have hSix := indexDeepSixCount_lower n d hd
  have hLast := indexLastCount_lower n d hd'
  have hCount : indexDeepAllCount n d =
      indexSharedAllCount n d + indexLateEightCount n d +
        (∑ i,(indexLateEightFarOtherLabels n d i).card) + (∑ i,(indexLateEightFarCleanLabels n d i).card) +
        (∑ i,(indexDeepSixLabels n d i).card) + (∑ i,(indexLastSecondLabels n d i).card) +
        (∑ i,(indexLastThirdLabels n d i).card) + ∑ i,(indexLastFourthLabels n d i).card := by
    unfold indexDeepAllCount indexSharedAllCount indexLateEightCount
    simp_rw [indexDeepFirst_card n d hd,indexDeepSecond_card n d hd,indexDeepThird_card n d,Finset.sum_add_distrib]
    ac_rfl
  rw [hCount]
  simp only [Nat.cast_add,lateEightFarWeight,lateEightWeight,deepSixWeight,lastWeight,lastSecondWeight,lastDeepWeight]
  linarith only [hShared,hLate,hOther,hClean,hSix,hLast]


end FibFrame.Gates
