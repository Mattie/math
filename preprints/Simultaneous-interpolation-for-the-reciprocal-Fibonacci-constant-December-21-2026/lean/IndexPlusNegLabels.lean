module

public import IndexPlusNegCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates

def indexPlusNegSlotPhase (odd : Bool) : ℤ := if odd then 2 else 0

def indexPlusNegLabel (odd : Bool) (t : ℤ) : ℤ := 4*t+indexPlusNegSlotPhase odd

def indexPlusNegSigns (odd : Bool) : Finset Bool := if odd then Finset.univ else {false}

def indexPlusNegSlots (odd : Bool) (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(indexPlusNegWindowLo n d-indexPlusNegSlotPhase odd)/4⌉
    ⌊(indexPlusNegWindowHi d-indexPlusNegSlotPhase odd)/4⌋

theorem indexPlusNegLabel_inj (odd : Bool) : Function.Injective (indexPlusNegLabel odd) := by
  intro t u h
  unfold indexPlusNegLabel at h
  omega

theorem indexPlusNegLabel_phase {odd : Bool} (t : ℤ) {s : Bool} (hs : s ∈ indexPlusNegSigns odd) :
    indexPlusNegPhase (indexPlusNegLabel odd t) s := by
  cases odd
  · have hh : s = false := by simpa [indexPlusNegSigns] using hs
    exact ⟨by unfold indexPlusNegLabel indexPlusNegSlotPhase; omega,Or.inr hh⟩
  · exact ⟨by unfold indexPlusNegLabel indexPlusNegSlotPhase; omega,
      Or.inl (by change (4*t+2)%4=2; omega)⟩

theorem indexPlusNegLabel_congr {odd odd' : Bool} {t u : ℤ}
    (he : indexPlusNegLabel odd t = indexPlusNegLabel odd' u) : odd=odd' := by
  cases odd <;> cases odd' <;> simp [indexPlusNegLabel,indexPlusNegSlotPhase] at he ⊢ <;> omega

theorem mem_indexPlusNegSlots {odd : Bool} {n d : ℕ} {t : ℤ} :
    t ∈ indexPlusNegSlots odd n d ↔
      indexPlusNegWindowLo n d ≤ (indexPlusNegLabel odd t:ℝ) ∧
      (indexPlusNegLabel odd t:ℝ) ≤ indexPlusNegWindowHi d := by
  unfold indexPlusNegSlots indexPlusNegLabel
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  push_cast
  constructor
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem indexPlusNegCell_label_inj {d : ℕ} {w v : ℤ}
    (h₁ : 12*w < 18*(d:ℤ)) (h₂ : 12*v < 18*(d:ℤ))
    (he : indexPlusNegCell d w = indexPlusNegCell d v) : w=v := by
  have hh := congrArg indexSpan he
  rw [indexPlusNegCell_span d w h₁,indexPlusNegCell_span d v h₂] at hh
  omega

theorem indexPlusNegCell_old_distinct (f : IndexFamily) {d : ℕ} (hd : 0 < d)
    (w v : ℤ) (hw : w%2=0) (hv : f.parity v) (h₁ : 12*w < 18*(d:ℤ))
    (he : indexPlusNegCell d w = f.chargeCell d v) :
    ¬ (2*(d:ℤ)) ∣ w-v := by
  have hsign : (f.chargeCell d v).1.positive = false := by rw [← he]; rfl
  have hneg : 12*v < f.right*d := by
    by_contra hn
    have hh := f.posCell_sign d v
    simp [IndexFamily.chargeCell,hn,hh] at hsign
  have hc : indexPlusNegCell d w = f.negCell d v := by
    simpa only [IndexFamily.chargeCell,hneg,ite_true] using he
  have hh := congrArg indexSpan hc
  rw [indexPlusNegCell_span d w h₁,indexSpan_negCell f d v hneg hv] at hh
  have hm : Mode.eightNeg = f.negMode := congrArg Prod.fst hc
  cases f <;> simp only [IndexFamily.right,IndexFamily.negMode,IndexFamily.parity] at hh hm hv
  case firstEven =>
    have he : w-v = d := by omega
    rw [he]
    apply indexNoRankBetween d 0 _ (by omega) <;> omega
  case firstOdd =>
    have he : w-v = d := by omega
    rw [he]
    apply indexNoRankBetween d 0 _ (by omega) <;> omega
  case third => omega
  case fourth => contradiction
  case fifth => contradiction

abbrev IndexPlusNegPick := Σ _ : Bool, ℤ × Bool

def indexPlusNegPicks (n d : ℕ) : Finset IndexPlusNegPick :=
  Finset.univ.sigma (fun odd : Bool => (indexPlusNegSlots odd n d).product (indexPlusNegSigns odd))

def indexPlusNegAssigned (d : ℕ) (a : IndexPlusNegPick) : Cell × IndexLabel :=
  (indexPlusNegCell d (indexPlusNegLabel a.1 a.2.1),(indexPlusNegLabel a.1 a.2.1,a.2.2))

def indexPlusNegAssignedPicks (n d : ℕ) : Finset (Cell × IndexLabel) :=
  (indexPlusNegPicks n d).image (indexPlusNegAssigned d)

def indexPlusNegLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexPlusNegAssignedPicks n d).filter (fun a => a.1 = indexCells n i)).image Prod.snd

theorem mem_indexPlusNegPicks {n d : ℕ} {a : IndexPlusNegPick} :
    a ∈ indexPlusNegPicks n d ↔ a.2.1 ∈ indexPlusNegSlots a.1 n d ∧ a.2.2 ∈ indexPlusNegSigns a.1 := by
  rcases a with ⟨odd,t,s⟩
  simp only [indexPlusNegPicks,Finset.mem_sigma,Finset.mem_univ,true_and]
  exact Finset.mem_product

theorem mem_indexPlusNegLabels {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel} :
    a ∈ indexPlusNegLabels n d i ↔ ∃ odd : Bool, ∃ t s,
      t ∈ indexPlusNegSlots odd n d ∧ s ∈ indexPlusNegSigns odd ∧
        indexCells n i = indexPlusNegCell d (indexPlusNegLabel odd t) ∧
        a = (indexPlusNegLabel odd t,s) := by
  unfold indexPlusNegLabels indexPlusNegAssignedPicks
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hy,hc⟩ := Finset.mem_filter.mp hy
    obtain ⟨⟨odd,t,s⟩,ha,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ht,hs⟩ := (mem_indexPlusNegPicks (n:=n) (d:=d) (a:=⟨odd,(t,s)⟩)).mp ha
    exact ⟨odd,t,s,ht,hs,hc.symm,rfl⟩
  · rintro ⟨odd,t,s,ht,hs,hi,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨indexPlusNegAssigned d ⟨odd,t,s⟩,Finset.mem_filter.mpr ⟨?_,hi.symm⟩,rfl⟩
    exact Finset.mem_image.mpr
      ⟨⟨odd,t,s⟩,(mem_indexPlusNegPicks (n:=n) (d:=d) (a:=⟨odd,(t,s)⟩)).mpr ⟨ht,hs⟩,rfl⟩

theorem indexPlusNegAssigned_inj (d : ℕ) : Function.Injective (indexPlusNegAssigned d) := by
  rintro ⟨f,t,s⟩ ⟨g,u,v⟩ h
  have hh : (indexPlusNegLabel f t,s) = (indexPlusNegLabel g u,v) := congrArg Prod.snd h
  have hL := congrArg Prod.fst hh
  have hS : s=v := congrArg Prod.snd hh
  have hf := indexPlusNegLabel_congr hL
  subst g v
  have htu := indexPlusNegLabel_inj f hL
  subst u
  rfl

theorem indexPlusNegLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexPlusNegLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  obtain ⟨odd,t,s,ht,hs,hi,rfl⟩ := mem_indexPlusNegLabels.mp ha
  exact indexPlusNeg_charge h hd _ s (indexPlusNegLabel_phase t hs) (mem_indexPlusNegSlots.mp ht).2 i hi

theorem indexPlusNegLabels_separated {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexPlusNegLabels n d i) (hb : b ∈ indexPlusNegLabels n d i)
    (hne : a ≠ b) : indexLabelSeparated d a b := by
  obtain ⟨f,t,s,ht,hs,hi,rfl⟩ := mem_indexPlusNegLabels.mp ha
  obtain ⟨g,u,v,hu,hv,hj,rfl⟩ := mem_indexPlusNegLabels.mp hb
  have h₁ := indexPlusNegWindow_room d _ (mem_indexPlusNegSlots.mp ht).2
  have h₂ := indexPlusNegWindow_room d _ (mem_indexPlusNegSlots.mp hu).2
  have hW := indexPlusNegCell_label_inj (by omega) (by omega) (hi.symm.trans hj)
  exact Or.inr ⟨hW,fun h => hne (Prod.ext hW h)⟩

theorem indexPlusNegLabels_old {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexPlusNegLabels n d i) (hb : b ∈ indexLabels n d i) :
    ¬ (2*(d:ℤ)) ∣ a.1-b.1 := by
  obtain ⟨f,t,s,ht,hs,hi,rfl⟩ := mem_indexPlusNegLabels.mp ha
  obtain ⟨g,u,v,hu,hv,hj,rfl⟩ := mem_indexLabels.mp hb
  have h₀ := indexPlusNegWindow_room d _ (mem_indexPlusNegSlots.mp ht).2
  exact indexPlusNegCell_old_distinct g hd _ _ (indexPlusNegLabel_phase t hs).1
    (g.label_parity u) (by omega) (hi.symm.trans hj)

theorem indexPlusNegLabels_not_plus {d n : ℕ} (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexPlusNegLabels n d i) (hb : b ∈ indexPlusLabels n d i) : False := by
  obtain ⟨f,t,s,ht,hs,hi,rfl⟩ := mem_indexPlusNegLabels.mp ha
  obtain ⟨g,u,v,hu,hj,rfl⟩ := mem_indexPlusLabels.mp hb
  have h : Mode.eightNeg = Mode.sixPos := congrArg Prod.fst (hi.symm.trans hj)
  contradiction

theorem indexPlusNegLabels_disjoint {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n) :
    Disjoint (indexPlusNegLabels n d i) (indexExteriorLabels n d i) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rcases Finset.mem_union.mp hb with hb|hb
  · exact indexPlusNegLabels_old hd i a a ha hb (by rw [sub_self]; exact dvd_zero _)
  · exact indexPlusNegLabels_not_plus i a a ha hb

theorem indexPlusNegLabelCount_eq (n d : ℕ) (hd : 0 < d) :
    (∑ i, (indexPlusNegLabels n d i).card) =
      ((indexPlusNegSlots false n d).card + 2*(indexPlusNegSlots true n d).card) := by
  classical
  let S := indexPlusNegAssignedPicks n d
  have hs : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨odd,t,s⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h₁,h₂⟩ := mem_indexPlusNegSlots.mp
      ((mem_indexPlusNegPicks (n:=n) (d:=d) (a:=⟨odd,(t,s)⟩)).mp ht).1
    exact indexPlusNegCell_mem n d _ hd h₁ h₂
  have hS := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hs
  rw [← Finset.sum_attach] at hS
  have hh (i : IndexCellNumber n) :
      (indexPlusNegLabels n d i).card = (S.filter (fun x => x.1 = indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  simp_rw [hh]
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [hIndex,← hS]
  unfold S indexPlusNegAssignedPicks
  rw [Finset.card_image_of_injective _ (indexPlusNegAssigned_inj d),indexPlusNegPicks,
    Finset.card_sigma,Fintype.sum_bool]
  change ((indexPlusNegSlots true n d).product (indexPlusNegSigns true)).card +
    ((indexPlusNegSlots false n d).product (indexPlusNegSigns false)).card = _
  calc
    _ = (indexPlusNegSlots true n d).card * (indexPlusNegSigns true).card +
        (indexPlusNegSlots false n d).card * (indexPlusNegSigns false).card :=
      congrArg₂ (·+·) (Finset.card_product _ _) (Finset.card_product _ _)
    _ = _ := by simp [indexPlusNegSigns,Nat.mul_comm,add_comm]

end FibFrame.Gates
