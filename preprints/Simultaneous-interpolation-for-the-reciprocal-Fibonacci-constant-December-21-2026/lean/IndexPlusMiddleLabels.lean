module

public import IndexPlusMiddleCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates

theorem indexPlusMiddleCell_mem (n d : ℕ) (w : ℤ) (hd : 0 < d)
    (hlo : indexPlusNegWindowLo n d ≤ (w:ℝ)) (hhi : (w:ℝ) ≤ indexPlusMiddleWindowHi n d) :
    indexPlusNegCell d w ∈ cells n := by
  have hR := indexPlusMiddleWindow_room n d w hhi
  have hr : 12*w < 18*(d:ℤ) := by omega
  refine mem_cells_real.mpr ⟨indexPlusNegCell_allowed d w hr,?_⟩
  have he := indexPlusNegCell_span d w hr
  have hh : 3*((indexPlusNegCell d w).2:ℝ) = 18*(d:ℝ)-12*(w:ℝ) := by
    simp only [indexSpan,indexPlusNegCell,Mode.slope,Nat.reduceDiv,Nat.cast_ofNat] at he
    exact_mod_cast he
  change ((indexPlusNegCell d w).2:ℝ) ≤ 8*(Mode.eightNeg.cutoff:ℝ)*n
  unfold indexPlusNegWindowLo at hlo
  linarith only [hh,hlo]

def indexPlusMiddleRawSlots (odd : Bool) (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(indexPlusNegWindowLo n d-indexPlusNegSlotPhase odd)/4⌉
    ⌊(indexPlusMiddleWindowHi n d-indexPlusNegSlotPhase odd)/4⌋

def indexPlusMiddleSlots (odd : Bool) (n d : ℕ) : Finset ℤ :=
  (indexPlusMiddleRawSlots odd n d).filter
    (fun t => indexPlusMiddleGuard d (indexPlusNegLabel odd t))

theorem mem_indexPlusMiddleRawSlots {odd : Bool} {n d : ℕ} {t : ℤ} :
    t ∈ indexPlusMiddleRawSlots odd n d ↔
      indexPlusNegWindowLo n d ≤ (indexPlusNegLabel odd t:ℝ) ∧
      (indexPlusNegLabel odd t:ℝ) ≤ indexPlusMiddleWindowHi n d := by
  unfold indexPlusMiddleRawSlots indexPlusNegLabel
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  push_cast
  constructor
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

def indexPlusMiddlePicks (n d : ℕ) : Finset IndexPlusNegPick :=
  Finset.univ.sigma (fun odd : Bool => (indexPlusMiddleSlots odd n d).product (indexPlusNegSigns odd))

def indexPlusMiddleAssignedPicks (n d : ℕ) : Finset (Cell × IndexLabel) :=
  (indexPlusMiddlePicks n d).image (indexPlusNegAssigned d)

def indexPlusMiddleLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexPlusMiddleAssignedPicks n d).filter (fun a => a.1 = indexCells n i)).image Prod.snd

theorem mem_indexPlusMiddlePicks {n d : ℕ} {a : IndexPlusNegPick} :
    a ∈ indexPlusMiddlePicks n d ↔ a.2.1 ∈ indexPlusMiddleSlots a.1 n d ∧ a.2.2 ∈ indexPlusNegSigns a.1 := by
  rcases a with ⟨odd,t,s⟩
  simp only [indexPlusMiddlePicks,Finset.mem_sigma,Finset.mem_univ,true_and]
  exact Finset.mem_product

theorem mem_indexPlusMiddleLabels {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel} :
    a ∈ indexPlusMiddleLabels n d i ↔ ∃ odd : Bool, ∃ t s,
      t ∈ indexPlusMiddleSlots odd n d ∧ s ∈ indexPlusNegSigns odd ∧
        indexCells n i = indexPlusNegCell d (indexPlusNegLabel odd t) ∧
        a = (indexPlusNegLabel odd t,s) := by
  unfold indexPlusMiddleLabels indexPlusMiddleAssignedPicks
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hy,hc⟩ := Finset.mem_filter.mp hy
    obtain ⟨⟨odd,t,s⟩,ha,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ht,hs⟩ := (mem_indexPlusMiddlePicks (n:=n) (d:=d) (a:=⟨odd,(t,s)⟩)).mp ha
    exact ⟨odd,t,s,ht,hs,hc.symm,rfl⟩
  · rintro ⟨odd,t,s,ht,hs,hi,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨indexPlusNegAssigned d ⟨odd,t,s⟩,Finset.mem_filter.mpr ⟨?_,hi.symm⟩,rfl⟩
    exact Finset.mem_image.mpr
      ⟨⟨odd,t,s⟩,(mem_indexPlusMiddlePicks (n:=n) (d:=d) (a:=⟨odd,(t,s)⟩)).mpr ⟨ht,hs⟩,rfl⟩

theorem indexPlusMiddleLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d)
    (P : IndexPivotData) (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexPlusMiddleLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexPlusMiddleLabels.mp ha
  exact indexPlusMiddle_window_charge h P hp hd _ s (indexPlusNegLabel_phase t hs)
    (Finset.mem_filter.mp ht).2 (mem_indexPlusMiddleRawSlots.mp (Finset.mem_filter.mp ht).1).2 i hi

theorem indexPlusMiddleLabels_separated {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexPlusMiddleLabels n d i) (hb : b ∈ indexPlusMiddleLabels n d i)
    (hne : a ≠ b) : indexLabelSeparated d a b := by
  obtain ⟨f,t,s,ht,hs,hi,rfl⟩ := mem_indexPlusMiddleLabels.mp ha
  obtain ⟨g,u,v,hu,hv,hj,rfl⟩ := mem_indexPlusMiddleLabels.mp hb
  have h₁ := indexPlusMiddleWindow_room n d _ (mem_indexPlusMiddleRawSlots.mp (Finset.mem_filter.mp ht).1).2
  have h₂ := indexPlusMiddleWindow_room n d _ (mem_indexPlusMiddleRawSlots.mp (Finset.mem_filter.mp hu).1).2
  have hW := indexPlusNegCell_label_inj (by omega) (by omega) (hi.symm.trans hj)
  exact Or.inr ⟨hW,fun h => hne (Prod.ext hW h)⟩

theorem indexPlusMiddleLabels_old {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexPlusMiddleLabels n d i) (hb : b ∈ indexLabels n d i) :
    ¬ (2*(d:ℤ)) ∣ a.1-b.1 := by
  obtain ⟨f,t,s,ht,hs,hi,rfl⟩ := mem_indexPlusMiddleLabels.mp ha
  obtain ⟨g,u,v,hu,hv,hj,rfl⟩ := mem_indexLabels.mp hb
  have h₀ := indexPlusMiddleWindow_room n d _ (mem_indexPlusMiddleRawSlots.mp (Finset.mem_filter.mp ht).1).2
  exact indexPlusNegCell_old_distinct g hd _ _ (indexPlusNegLabel_phase t hs).1
    (g.label_parity u) (by omega) (hi.symm.trans hj)

theorem indexPlusMiddleLabels_not_plus {d n : ℕ} (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexPlusMiddleLabels n d i) (hb : b ∈ indexPlusLabels n d i) : False := by
  obtain ⟨f,t,s,ht,hs,hi,rfl⟩ := mem_indexPlusMiddleLabels.mp ha
  obtain ⟨g,u,v,hu,hj,rfl⟩ := mem_indexPlusLabels.mp hb
  have h : Mode.eightNeg = Mode.sixPos := congrArg Prod.fst (hi.symm.trans hj)
  contradiction

theorem indexPlusMiddleLabels_disjoint {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n) :
    Disjoint (indexPlusMiddleLabels n d i) (indexExteriorLabels n d i) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rcases Finset.mem_union.mp hb with hb|hb
  · exact indexPlusMiddleLabels_old hd i a a ha hb (by rw [sub_self]; exact dvd_zero _)
  · exact indexPlusMiddleLabels_not_plus i a a ha hb

theorem indexPlusMiddleLabelCount_eq (n d : ℕ) (hd : 0 < d) :
    (∑ i, (indexPlusMiddleLabels n d i).card) =
      ((indexPlusMiddleSlots false n d).card + 2*(indexPlusMiddleSlots true n d).card) := by
  classical
  let S := indexPlusMiddleAssignedPicks n d
  have hs : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨odd,t,s⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h₁,h₂⟩ := mem_indexPlusMiddleRawSlots.mp
      (Finset.mem_filter.mp ((mem_indexPlusMiddlePicks (n:=n) (d:=d) (a:=⟨odd,(t,s)⟩)).mp ht).1).1
    exact indexPlusMiddleCell_mem n d _ hd h₁ h₂
  have hS := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hs
  rw [← Finset.sum_attach] at hS
  have hh (i : IndexCellNumber n) :
      (indexPlusMiddleLabels n d i).card = (S.filter (fun x => x.1 = indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  simp_rw [hh]
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [hIndex,← hS]
  unfold S indexPlusMiddleAssignedPicks
  rw [Finset.card_image_of_injective _ (indexPlusNegAssigned_inj d),indexPlusMiddlePicks,
    Finset.card_sigma,Fintype.sum_bool]
  change ((indexPlusMiddleSlots true n d).product (indexPlusNegSigns true)).card +
    ((indexPlusMiddleSlots false n d).product (indexPlusNegSigns false)).card = _
  calc
    _ = (indexPlusMiddleSlots true n d).card * (indexPlusNegSigns true).card +
        (indexPlusMiddleSlots false n d).card * (indexPlusNegSigns false).card :=
      congrArg₂ (·+·) (Finset.card_product _ _) (Finset.card_product _ _)
    _ = _ := by simp [indexPlusNegSigns,Nat.mul_comm,add_comm]

end FibFrame.Gates
