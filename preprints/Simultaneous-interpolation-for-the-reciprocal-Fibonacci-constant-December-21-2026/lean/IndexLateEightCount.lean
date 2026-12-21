module

public import IndexTailEightCount

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open FibonacciMassCross (rankRamp)
open scoped BigOperators
namespace FibFrame.Gates

def indexLateEightLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexTailEightSlots false n d).filter
    (fun t => indexPlusNegCell d (indexPlusNegLabel false t)=indexCells n i)).image
    (fun t => (indexPlusNegLabel false t,true))

theorem mem_indexLateEightLabels {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel} :
    a ∈ indexLateEightLabels n d i ↔ ∃ t ∈ indexTailEightSlots false n d,
      indexCells n i=indexPlusNegCell d (indexPlusNegLabel false t) ∧
        a=(indexPlusNegLabel false t,true) := by
  constructor
  · intro ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hh,he⟩ := Finset.mem_filter.mp ht
    exact ⟨t,hh,he.symm,rfl⟩
  · rintro ⟨t,ht,hi,rfl⟩
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hi.symm⟩,rfl⟩

theorem indexLateEightLabels_conditions {n d : ℕ} {i : IndexCellNumber n} {w : ℤ} {s : Bool}
    (h : (w,s) ∈ indexLateEightLabels n d i) :
    s=true ∧ w%4=0 ∧ 12*w+24≤9*(d:ℤ) ∧ indexTailEightGuard d w ∧
      (w:ℝ)≤(8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n ∧ indexCells n i=indexPlusNegCell d w := by
  obtain ⟨t,ht,hi,he⟩ := mem_indexLateEightLabels.mp h
  cases he
  obtain ⟨hr,hG⟩ := Finset.mem_filter.mp ht
  obtain ⟨hLo,hHi⟩ := mem_indexTailEightRawSlots.mp hr
  have hW : 12*(indexPlusNegLabel false t:ℝ)+24 ≤ 9*(d:ℝ) := by
    unfold indexTailEightHi at hHi
    linarith only [hHi]
  exact ⟨rfl,by simp [indexPlusNegLabel,indexPlusNegSlotPhase],by exact_mod_cast hW,hG,indexTailEight_slot_cap hLo hHi,hi⟩

theorem indexLateEightLabels_mode {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a ∈ indexLateEightLabels n d i) : (indexCells n i).1=.eightNeg := by
  obtain ⟨t,ht,hi,rfl⟩ := mem_indexLateEightLabels.mp ha
  rw [hi]
  rfl

theorem indexLateEightLabels_separated {n d : ℕ} (i : IndexCellNumber n) (a b : IndexLabel)
    (ha : a ∈ indexLateEightLabels n d i) (hb : b ∈ indexLateEightLabels n d i) (hne : a≠b) :
    indexLabelSeparated d a b := by
  obtain ⟨t,ht,hi,rfl⟩ := mem_indexLateEightLabels.mp ha
  obtain ⟨u,hu,hj,rfl⟩ := mem_indexLateEightLabels.mp hb
  obtain ⟨_,_,hA,_,_,_⟩ := indexLateEightLabels_conditions ha
  obtain ⟨_,_,hB,_,_,_⟩ := indexLateEightLabels_conditions hb
  exact (hne (Prod.ext (indexPlusNegCell_label_inj (by omega) (by omega) (hi.symm.trans hj)) rfl)).elim

theorem indexLateEightLabelsCount_eq (n d : ℕ) (hd : 0 < d) :
    (∑ i, (indexLateEightLabels n d i).card)=(indexTailEightSlots false n d).card := by
  classical
  let S := indexTailEightSlots false n d
  let f := fun t => indexPlusNegCell d (indexPlusNegLabel false t)
  have hs : (S : Set ℤ).MapsTo f (cells n : Set Cell) := by
    intro t ht
    have hM := indexTailEightSlots_subset false n d ht
    obtain ⟨hl,hu⟩ := mem_indexPlusMiddleRawSlots.mp (Finset.mem_filter.mp hM).1
    exact indexPlusMiddleCell_mem n d _ hd hl hu
  have hS := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hs
  rw [← Finset.sum_attach] at hS
  have hh (i : IndexCellNumber n) :
      (indexLateEightLabels n d i).card=(S.filter (fun t => f t=indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro t ht u hu he
    exact indexPlusNegLabel_inj false (congrArg Prod.fst he)
  simp_rw [hh]
  rw [show (∑ i : IndexCellNumber n, (S.filter (fun t => f t=indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun t => f t=b.val)).card from
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl),← hS]

def indexLateEightCount (n d : ℕ) : ℕ := ∑ i, (indexLateEightLabels n d i).card

theorem indexLateEightCount_lower (n d : ℕ) (hd : 0 < d) :
    (1/2:ℝ)*rankRamp Numeric.c (8/3) n d-7 ≤ (indexLateEightCount n d:ℝ) := by
  unfold indexLateEightCount
  rw [indexLateEightLabelsCount_eq n d hd]
  exact indexTailEight_slots_lower false n d

end FibFrame.Gates
