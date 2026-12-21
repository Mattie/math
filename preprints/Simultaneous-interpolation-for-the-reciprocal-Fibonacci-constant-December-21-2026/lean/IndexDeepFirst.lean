module

public import IndexSharedMerge
public import IndexLateEightLabels
public import IndexLateEightFarLabels

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open FibonacciMass
namespace FibFrame.Gates

def indexDeepFirst (n d : ℕ) (i : IndexCellNumber n) :=
  indexSharedFirst n d i ∪ indexLateEightLabels n d i

private theorem indexDeepFirst_flip {d : ℕ} {a b : IndexLabel} (h : indexLabelSeparated d a b) :
    indexLabelSeparated d b a := by
  rcases h with h|⟨he,hs⟩
  · left
    intro hd
    apply h
    rw [← neg_sub]
    exact dvd_neg.mpr hd
  · exact Or.inr ⟨he.symm,Ne.symm hs⟩

private theorem indexDeepFirst_cross {n d : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a∈indexLateEightLabels n d i) (hb : b∈indexSharedFirst n d i) :
    indexLabelSeparated d a b := by
  obtain ⟨w,s⟩ := a
  obtain ⟨rfl,hw,hU,hW,hCap,hi⟩ := indexLateEightLabels_conditions ha
  have hm : (indexCells n i).1=.eightNeg := by rw [hi]; rfl
  rcases Finset.mem_union.mp hb with hb|hb
  · rcases Finset.mem_union.mp hb with hb|hb
    · obtain ⟨t,ht,hj,rfl⟩ := mem_indexSharedSixLabels.mp hb
      have hn : (indexCells n i).1=.sixNeg := by rw [hj]; rfl
      simp [hm] at hn
    · obtain ⟨t,ht,hj,rfl⟩ := mem_indexSharedSixNegativeLabels.mp hb
      have hn : (indexCells n i).1=.sixNeg := by rw [hj]; rfl
      simp [hm] at hn
  · rcases Finset.mem_union.mp hb with hb|hb
    · rcases Finset.mem_union.mp hb with hb|hb
      · rcases Finset.mem_union.mp hb with hb|hb
        · obtain ⟨f,t,v,ht,hv,hj,rfl⟩ := mem_indexLabels.mp hb
          exact Or.inl (indexPlusNegCell_old_distinct f hd w _ (by omega) (f.label_parity t)
            (by omega) (hi.symm.trans hj))
        · obtain ⟨f,t,v,ht,hj,rfl⟩ := mem_indexPlusLabels.mp hb
          have hn : (indexCells n i).1=.sixPos := by rw [hj]; rfl
          simp [hm] at hn
      · obtain ⟨odd,t,v,ht,hv,hj,rfl⟩ := mem_indexPlusMiddleLabels.mp hb
        have hr : 12*indexPlusNegLabel odd t<18*(d:ℤ) := by
          have hh := (indexCells_allowed n i).1
          rw [hj] at hh
          change 0<(6*(d:ℤ)-4*indexPlusNegLabel odd t).toNat at hh
          omega
        have he := indexPlusNegCell_label_inj (by omega) hr (hi.symm.trans hj)
        refine Or.inr ⟨he,?_⟩
        intro he'
        apply indexLateEightLabels_not_old_phase ha
        change true=v at he'
        rw [he,he']
        exact indexPlusNegLabel_phase t hv
    · have hn := indexFrontLateLabels_mode hb
      simp [hm] at hn

theorem indexDeepFirst_charged {p e d n : ℕ} (h : IndexRootParameters p e d)
    (he : e = (Nat.fib d).factorization p) (hp : ¬p ∣ indexPivotData.c.natAbs) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a∈indexDeepFirst n d i) :
    IndexCharged (indexCells n) i p e d a := by
  rcases Finset.mem_union.mp ha with ha|ha
  · exact indexSharedFirst_charged h he hp hd i a ha
  · exact indexLateEightLabels_charged h he indexPivotData hp hd i a ha

theorem indexDeepFirst_separated {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a∈indexDeepFirst n d i) (hb : b∈indexDeepFirst n d i)
    (hne : a≠b) : indexLabelSeparated d a b := by
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact indexSharedFirst_separated hd i a b ha hb hne
  · exact indexDeepFirst_flip (indexDeepFirst_cross hd i b a hb ha)
  · exact indexDeepFirst_cross hd i a b ha hb
  · exact indexLateEightLabels_separated i a b ha hb hne

theorem indexDeepFirst_card (n d : ℕ) (hd : 400 < d) (i : IndexCellNumber n) :
    (indexDeepFirst n d i).card=(indexSharedFirst n d i).card+(indexLateEightLabels n d i).card := by
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro a ha hb
  rcases indexDeepFirst_cross (by omega) i a a hb ha with h|⟨_,h⟩
  · exact h (by simp)
  · exact h rfl

theorem indexLateEightFarLabels_deepFirst (S : Bool→Finset Bool) (n d : ℕ) (i : IndexCellNumber n) :
    indexLateEightFarLabels S n d i ⊆ indexDeepFirst n d i := by
  intro a ha
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexLateEightFarLabels.mp ha
  have hT := indexLateEightFar_subset_slots odd n d ht
  by_cases hold : s∈indexPlusNegSigns odd
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (mem_indexPlusMiddleLabels.mpr ⟨odd,t,s,indexTailEightSlots_subset odd n d hT,hold,hi,rfl⟩))))))))
  · have hOdd : odd=false := by cases odd <;> simp [indexPlusNegSigns] at hold ⊢
    subst odd
    have hSign : s=true := by cases s <;> simp [indexPlusNegSigns] at hold ⊢
    subst s
    exact Finset.mem_union.mpr (Or.inr (mem_indexLateEightLabels.mpr ⟨t,hT,hi,rfl⟩))

theorem indexLateEightFarOther_deepFirst (n d : ℕ) (i : IndexCellNumber n) :
    indexLateEightFarOtherLabels n d i ⊆ indexDeepFirst n d i :=
  indexLateEightFarLabels_deepFirst _ n d i

theorem indexLateEightFarOtherLabels_mode {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a∈indexLateEightFarOtherLabels n d i) : (indexCells n i).1=.eightNeg :=
  indexLateEightFarLabels_mode ha

theorem indexLateEightFarCleanLabels_mode {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a∈indexLateEightFarCleanLabels n d i) : (indexCells n i).1=.eightNeg :=
  indexLateEightFarLabels_mode ha

theorem indexLateEightFarClean_frontSecond (n d : ℕ) (i : IndexCellNumber n) :
    indexLateEightFarCleanLabels n d i ⊆ indexFrontSecond n d i := by
  intro a ha
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
    (Finset.mem_union.mpr (Or.inr (indexLateEightFarCleanLabels_tail n d i ha))))))))

theorem indexLateEightFarOther_disjoint_second (n d : ℕ) (hd : 400<d) (i : IndexCellNumber n) :
    Disjoint (indexLateEightFarOtherLabels n d i) (indexFrontSecond n d i) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have he := indexLateEightFarOtherLabels_mode ha
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexLateEightFarLabels.mp ha
  obtain ⟨hw,hLo,hHi,hCap⟩ := indexLateEightFar_record ht
  rcases Finset.mem_union.mp hb with hb|hb
  · rcases Finset.mem_union.mp hb with hb|hb
    · rcases Finset.mem_union.mp hb with hb|hb
      · rcases Finset.mem_union.mp hb with hb|hb
        · obtain ⟨hj,_,_,_,_⟩ := indexTwoLabels_conditions hb
          have hv := congrArg Prod.snd (hj.symm.trans hi)
          change (2*(d:ℤ)-4*indexPlusNegLabel odd t).toNat=(6*(d:ℤ)-4*indexPlusNegLabel odd t).toNat at hv
          omega
        · have hv : indexPlusNegLabel odd t%2=1 :=
            (Finset.mem_union.mp hb).elim (fun h => (oddLabels_mem h).2.1) (fun h => (oddLabels_mem h).2.1)
          omega
      · rcases Finset.mem_union.mp hb with hb|hb
        · have hm := congrArg Prod.fst (indexTailLabels_conditions hb).1
          rw [he] at hm
          change Mode.eightNeg=Mode.sixNeg at hm
          contradiction
        · exact Finset.disjoint_left.mp (indexLateEightFarOtherLabels_not_tail n d i) ha hb
    · have hm := congrArg Prod.fst (indexEndWideLabels_conditions hb).1
      rw [he] at hm
      change Mode.eightNeg=Mode.oneNeg at hm
      contradiction
  · have hm := indexFrontTwoLabels_mode ((indexFrontDoubleLabels_subset n d i) hb)
    simp [he] at hm

theorem indexLateEightFarClean_disjoint_third (n d : ℕ) (i : IndexCellNumber n) :
    Disjoint (indexLateEightFarCleanLabels n d i) (indexFrontThird n d i) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have hm := indexLateEightFarCleanLabels_mode ha
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexLateEightFarLabels.mp ha
  have hw := (indexLateEightFar_record ht).1
  rcases Finset.mem_union.mp hb with hb|hb
  · have ho : indexPlusNegLabel odd t%2=1 :=
      (Finset.mem_union.mp hb).elim (fun h => (oddLabels_mem (Finset.mem_filter.mp h).1).2.1)
        (fun h => (oddLabels_mem (Finset.mem_filter.mp h).1).2.1)
    omega
  · have he := congrArg Prod.fst (indexEndTripleLabels_conditions hb).2.2
    rw [hm] at he
    change Mode.eightNeg=Mode.oneNeg at he
    contradiction

end FibFrame.Gates
