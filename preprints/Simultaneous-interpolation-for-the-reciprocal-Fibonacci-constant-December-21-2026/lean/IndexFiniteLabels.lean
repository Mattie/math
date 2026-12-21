module

public import IndexLabelDistinct
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates

abbrev IndexSourcePick := Σ _ : IndexFamily, ℤ × Bool

def indexPicks (n d : ℕ) : Finset IndexSourcePick :=
  Finset.univ.sigma (fun f : IndexFamily => (f.slots n d).product f.signs)

def indexAssigned (d : ℕ) (a : IndexSourcePick) : Cell × IndexLabel :=
  (a.1.chargeCell d (a.1.label a.2.1),(a.1.label a.2.1,a.2.2))

def indexAssignedPicks (n d : ℕ) : Finset (Cell × IndexLabel) := (indexPicks n d).image (indexAssigned d)

def indexLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexAssignedPicks n d).filter (fun a => a.1 = indexCells n i)).image Prod.snd

theorem mem_indexPicks {n d : ℕ} {a : IndexSourcePick} :
    a ∈ indexPicks n d ↔ a.2.1 ∈ a.1.slots n d ∧ a.2.2 ∈ a.1.signs := by
  rcases a with ⟨f,t,s⟩
  simp only [indexPicks,Finset.mem_sigma,Finset.mem_univ,true_and]
  exact Finset.mem_product

theorem mem_indexLabels {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel} :
    a ∈ indexLabels n d i ↔ ∃ f : IndexFamily, ∃ t s,
      t ∈ f.slots n d ∧ s ∈ f.signs ∧
      indexCells n i = f.chargeCell d (f.label t) ∧ a = (f.label t,s) := by
  unfold indexLabels indexAssignedPicks
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hy,hc⟩ := Finset.mem_filter.mp hy
    obtain ⟨⟨f,t,s⟩,ha,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ht,hs⟩ := mem_indexPicks.mp ha
    exact ⟨f,t,s,ht,hs,hc.symm,rfl⟩
  · rintro ⟨f,t,s,ht,hs,hi,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨indexAssigned d ⟨f,t,s⟩,Finset.mem_filter.mpr ⟨?_,hi.symm⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨f,t,s⟩,mem_indexPicks.mpr ⟨ht,hs⟩,rfl⟩

theorem indexAssigned_inj (d : ℕ) (hd : 0 < d) : Function.Injective (indexAssigned d) := by
  rintro ⟨f,t,s⟩ ⟨g,u,v⟩ h
  have hC : f.chargeCell d (f.label t) = g.chargeCell d (g.label u) := congrArg Prod.fst h
  have hh : (f.label t,s) = (g.label u,v) := congrArg Prod.snd h
  have hL := congrArg Prod.fst hh
  have hS := congrArg Prod.snd hh
  have hf := (indexChargeCell_near f g d hd _ _ (f.label_parity t) (g.label_parity u) hC).2.2 hL
  change s = v at hS
  subst g v
  have ht := f.label_injective hL
  subst u
  rfl

theorem indexLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d)
    (P : IndexPivotData) (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  obtain ⟨f,t,s,ht,hs,hi,rfl⟩ := mem_indexLabels.mp ha
  exact indexChargeCell_rule f h P hp hd t s ht hs i hi

theorem indexLabels_separated {d n : ℕ} (hd : 0 < d)
    (i : IndexCellNumber n) (a b : IndexLabel) (ha : a ∈ indexLabels n d i)
    (hb : b ∈ indexLabels n d i) (hne : a ≠ b) : indexLabelSeparated d a b := by
  obtain ⟨f,t,s,ht,hs,hi,rfl⟩ := mem_indexLabels.mp ha
  obtain ⟨g,u,v,hu,hv,hj,rfl⟩ := mem_indexLabels.mp hb
  obtain ⟨hlo,hhi,_⟩ := indexChargeCell_near f g d hd _ _ (f.label_parity t) (g.label_parity u)
    (hi.symm.trans hj)
  by_cases hh : f.label t = g.label u
  · exact Or.inr ⟨hh,fun hn => hne (Prod.ext hh hn)⟩
  · apply Or.inl
    by_cases ho : f.label t < g.label u
    · apply indexNoRankBetween d (-1) _ (by omega) <;> omega
    · apply indexNoRankBetween d 0 _ (by omega) <;> omega

def indexLabelCount (n d : ℕ) : ℕ := ∑ i, (indexLabels n d i).card

theorem indexLabelCount_eq (n d : ℕ) (hd : 0 < d) :
    indexLabelCount n d = ∑ f : IndexFamily, (f.slots n d).card * f.signs.card := by
  classical
  let S := indexAssignedPicks n d
  have hs : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨f,t,s⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    exact indexChargeCell_mem f hd (mem_indexPicks.mp ht).1
  have hS := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hs
  rw [← Finset.sum_attach] at hS
  have hh (i : IndexCellNumber n) :
      (indexLabels n d i).card = (S.filter (fun x => x.1 = indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  unfold indexLabelCount
  simp_rw [hh]
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [hIndex,← hS]
  unfold S indexAssignedPicks
  rw [Finset.card_image_of_injective _ (indexAssigned_inj d hd),indexPicks,Finset.card_sigma]
  exact Finset.sum_congr rfl (fun _ _ => Finset.card_product _ _)

end FibFrame.Gates
