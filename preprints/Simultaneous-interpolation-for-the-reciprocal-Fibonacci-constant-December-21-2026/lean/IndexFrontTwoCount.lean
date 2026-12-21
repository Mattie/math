module

public import IndexFrontTwoCharge
public import MassCrossRamp

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open FibonacciMassCross (rankRamp)
open scoped BigOperators
namespace FibFrame.Gates

def indexFrontTwoLabel (d : ℕ) (t : ℤ) : ℤ := d+4*t+2

theorem indexFrontTwoLabel_phase (d : ℕ) (t : ℤ) : (indexFrontTwoLabel d t-d)%4=2 := by
  unfold indexFrontTwoLabel
  omega

def indexFrontTwoSlots (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(indexFrontTwoWindowLo n d-d-2)/4⌉ ⌊(indexFrontTwoWindowHi n d-d-2)/4⌋

theorem mem_indexFrontTwoSlots {n d : ℕ} {t : ℤ} :
    t ∈ indexFrontTwoSlots n d ↔
      indexFrontTwoWindowLo n d ≤ (indexFrontTwoLabel d t:ℝ) ∧
      (indexFrontTwoLabel d t:ℝ) ≤ indexFrontTwoWindowHi n d := by
  unfold indexFrontTwoSlots indexFrontTwoLabel
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  push_cast
  constructor
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

def indexFrontTwoAssigned (d : ℕ) (a : ℤ × Bool) : Cell × IndexLabel :=
  (indexFrontTwoCell d (indexFrontTwoLabel d a.1),(indexFrontTwoLabel d a.1,a.2))

def indexFrontTwoAssignedPicks (n d : ℕ) : Finset (Cell × IndexLabel) :=
  ((indexFrontTwoSlots n d).product Finset.univ).image (indexFrontTwoAssigned d)

def indexFrontTwoLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexFrontTwoAssignedPicks n d).filter (fun a => a.1 = indexCells n i)).image Prod.snd

theorem mem_indexFrontTwoLabels {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel} :
    a ∈ indexFrontTwoLabels n d i ↔ ∃ t s,
      t ∈ indexFrontTwoSlots n d ∧ indexCells n i = indexFrontTwoCell d (indexFrontTwoLabel d t) ∧
      a = (indexFrontTwoLabel d t,s) := by
  unfold indexFrontTwoLabels indexFrontTwoAssignedPicks
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hy,hc⟩ := Finset.mem_filter.mp hy
    obtain ⟨⟨t,s⟩,ha,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨t,s,(Finset.mem_product.mp ha).1,hc.symm,rfl⟩
  · rintro ⟨t,s,ht,hi,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨indexFrontTwoAssigned d (t,s),Finset.mem_filter.mpr ⟨?_,hi.symm⟩,rfl⟩
    exact Finset.mem_image.mpr ⟨(t,s),Finset.mem_product.mpr ⟨ht,Finset.mem_univ _⟩,rfl⟩

theorem indexFrontTwoLabels_mode {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel}
    (ha : a ∈ indexFrontTwoLabels n d i) : (indexCells n i).1 = Mode.twoPos := by
  obtain ⟨t,s,ht,hi,he⟩ := mem_indexFrontTwoLabels.mp ha
  rw [hi]
  rfl

theorem indexFrontTwoLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexFrontTwoLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  obtain ⟨t,s,ht,hi,rfl⟩ := mem_indexFrontTwoLabels.mp ha
  exact indexFront_two_charge h hd _ s (indexFrontTwoLabel_phase d t) (mem_indexFrontTwoSlots.mp ht).1 i hi

theorem indexFrontTwoLabels_separated {d n : ℕ} (i : IndexCellNumber n) (a b : IndexLabel)
    (ha : a ∈ indexFrontTwoLabels n d i) (hb : b ∈ indexFrontTwoLabels n d i) (hne : a ≠ b) :
    indexLabelSeparated d a b := by
  obtain ⟨t,s,ht,hi,rfl⟩ := mem_indexFrontTwoLabels.mp ha
  obtain ⟨u,v,hu,hj,rfl⟩ := mem_indexFrontTwoLabels.mp hb
  have h₁ := indexFrontTwo_room n d _ (mem_indexFrontTwoSlots.mp ht).1
  have h₂ := indexFrontTwo_room n d _ (mem_indexFrontTwoSlots.mp hu).1
  have hh := congrArg indexSpan (hi.symm.trans hj)
  rw [indexFrontTwo_span _ _ (by omega),indexFrontTwo_span _ _ (by omega)] at hh
  have he : indexFrontTwoLabel d t = indexFrontTwoLabel d u := by omega
  exact Or.inr ⟨he,fun h => hne (Prod.ext he h)⟩

theorem indexFrontTwoAssigned_inj (d : ℕ) : Function.Injective (indexFrontTwoAssigned d) := by
  rintro ⟨t,s⟩ ⟨u,v⟩ he
  have hQ : (indexFrontTwoLabel d t,s) = (indexFrontTwoLabel d u,v) := congrArg Prod.snd he
  have hL := congrArg Prod.fst hQ
  have hs := congrArg Prod.snd hQ
  unfold indexFrontTwoLabel at hL
  exact Prod.ext (by omega) hs

def indexFrontTwoCount (n d : ℕ) : ℕ := ∑ i, (indexFrontTwoLabels n d i).card

theorem indexFrontTwoCount_eq (n d : ℕ) :
    indexFrontTwoCount n d = 2*(indexFrontTwoSlots n d).card := by
  classical
  let S := indexFrontTwoAssignedPicks n d
  have hs : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨t,s⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h₁,h₂⟩ := mem_indexFrontTwoSlots.mp (Finset.mem_product.mp ht).1
    exact indexFrontTwo_mem n d _ (indexFrontTwoLabel_phase d t) h₁ h₂
  have hS := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hs
  rw [← Finset.sum_attach] at hS
  have hh (i : IndexCellNumber n) :
      (indexFrontTwoLabels n d i).card = (S.filter (fun x => x.1 = indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  unfold indexFrontTwoCount
  simp_rw [hh]
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [hIndex,← hS]
  unfold S indexFrontTwoAssignedPicks
  rw [Finset.card_image_of_injective _ (indexFrontTwoAssigned_inj d)]
  exact (Finset.card_product (indexFrontTwoSlots n d) (Finset.univ : Finset Bool)).trans (by simp [Nat.mul_comm])

theorem indexFrontTwoCount_lower (n d : ℕ) :
    rankRamp ((Numeric.z-Numeric.b:ℚ):ℝ) 6 n d-4 ≤ (indexFrontTwoCount n d:ℝ) := by
  let a := (indexFrontTwoWindowLo n d-d-2)/4
  let b := (indexFrontTwoWindowHi n d-d-2)/4
  let x := (n:ℝ)*((Numeric.z-Numeric.b:ℚ):ℝ)-(d:ℝ)/6
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*x-1/2 := by
    unfold a b x indexFrontTwoWindowLo indexFrontTwoWindowHi Mode.cutoff
    push_cast
    ring
  rw [indexFrontTwoCount_eq]
  change max 0 x-4 ≤ ((2*(Finset.Icc ⌈a⌉ ⌊b⌋).card:ℕ):ℝ)
  rw [Int.card_Icc]
  push_cast
  rcases le_or_gt x 0 with h|h
  · rw [max_eq_left h]
    exact (by norm_num : (0:ℝ)-4 ≤ 0).trans (by positivity)
  · rw [max_eq_right h.le]
    linarith only [h₁,h₂,h₄,hh]

end FibFrame.Gates
