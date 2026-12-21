module

public import IndexFrontTwoCount
public import IndexFrontTwoDouble
public import MassCrossRamp

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open FibonacciMassCross (rankRamp)
open scoped BigOperators
namespace FibFrame.Gates

def indexFrontDoubleSlots (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(indexFrontDoubleWindowLo n d-d-2)/4⌉ ⌊(indexFrontTwoWindowHi n d-d-2)/4⌋

theorem mem_indexFrontDoubleSlots {n d : ℕ} {t : ℤ} :
    t ∈ indexFrontDoubleSlots n d ↔
      indexFrontDoubleWindowLo n d ≤ (indexFrontTwoLabel d t:ℝ) ∧
      (indexFrontTwoLabel d t:ℝ) ≤ indexFrontTwoWindowHi n d := by
  unfold indexFrontDoubleSlots indexFrontTwoLabel
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  push_cast
  constructor
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

def indexFrontDoubleAssignedPicks (n d : ℕ) : Finset (Cell × IndexLabel) :=
  ((indexFrontDoubleSlots n d).product Finset.univ).image (indexFrontTwoAssigned d)

def indexFrontDoubleLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  ((indexFrontDoubleAssignedPicks n d).filter (fun a => a.1 = indexCells n i)).image Prod.snd

theorem mem_indexFrontDoubleLabels {n d : ℕ} {i : IndexCellNumber n} {a : IndexLabel} :
    a ∈ indexFrontDoubleLabels n d i ↔ ∃ t s,
      t ∈ indexFrontDoubleSlots n d ∧ indexCells n i = indexFrontTwoCell d (indexFrontTwoLabel d t) ∧
      a = (indexFrontTwoLabel d t,s) := by
  unfold indexFrontDoubleLabels indexFrontDoubleAssignedPicks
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

theorem indexFrontDoubleSlots_subset (n d : ℕ) :
    indexFrontDoubleSlots n d ⊆ indexFrontTwoSlots n d := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_indexFrontDoubleSlots.mp ht
  apply mem_indexFrontTwoSlots.mpr
  refine ⟨?_,h₂⟩
  unfold indexFrontDoubleWindowLo at h₁
  unfold indexFrontTwoWindowLo
  linarith only [h₁,Nat.cast_nonneg (α:=ℝ) d]

theorem indexFrontDoubleLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexFrontDoubleLabels n d i ⊆ indexFrontTwoLabels n d i := by
  intro a ha
  obtain ⟨t,s,ht,hi,rfl⟩ := mem_indexFrontDoubleLabels.mp ha
  exact mem_indexFrontTwoLabels.mpr ⟨t,s,indexFrontDoubleSlots_subset n d ht,hi,rfl⟩

theorem indexFrontDoubleLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexFrontDoubleLabels n d i) :
    IndexDoubleCharged (indexCells n) i p e d a := by
  obtain ⟨t,s,ht,hi,rfl⟩ := mem_indexFrontDoubleLabels.mp ha
  exact indexFront_two_double h hd _ s (mem_indexFrontDoubleSlots.mp ht).1 i hi

def indexFrontDoubleCount (n d : ℕ) : ℕ := ∑ i, (indexFrontDoubleLabels n d i).card

theorem indexFrontDoubleCount_eq (n d : ℕ) :
    indexFrontDoubleCount n d = 2*(indexFrontDoubleSlots n d).card := by
  classical
  let S := indexFrontDoubleAssignedPicks n d
  have hs : (S : Set (Cell × IndexLabel)).MapsTo Prod.fst (cells n : Set Cell) := by
    intro a ha
    obtain ⟨⟨t,s⟩,ht,rfl⟩ := Finset.mem_image.mp ha
    have hFirst := indexFrontDoubleSlots_subset n d (Finset.mem_product.mp ht).1
    obtain ⟨hL,hU⟩ := mem_indexFrontTwoSlots.mp hFirst
    exact indexFrontTwo_mem n d _ (indexFrontTwoLabel_phase d t) hL hU
  have hS := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=cells n) hs
  rw [← Finset.sum_attach] at hS
  have hh (i : IndexCellNumber n) :
      (indexFrontDoubleLabels n d i).card = (S.filter (fun x => x.1 = indexCells n i)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  unfold indexFrontDoubleCount
  simp_rw [hh]
  have hIndex : (∑ i : IndexCellNumber n, (S.filter (fun x => x.1 = indexCells n i)).card) =
      ∑ b ∈ (cells n).attach, (S.filter (fun x => x.1 = b.val)).card :=
    Fintype.sum_equiv (indexOrder n) _ _ (fun _ => rfl)
  rw [hIndex,← hS]
  unfold S indexFrontDoubleAssignedPicks
  rw [Finset.card_image_of_injective _ (indexFrontTwoAssigned_inj d)]
  exact (Finset.card_product (indexFrontDoubleSlots n d) (Finset.univ : Finset Bool)).trans (by simp [Nat.mul_comm])

theorem indexFrontDoubleCount_lower (n d : ℕ) :
    rankRamp ((Numeric.z-Numeric.b:ℚ):ℝ) 3 n d-4 ≤ (indexFrontDoubleCount n d:ℝ) := by
  let a := (indexFrontDoubleWindowLo n d-d-2)/4
  let b := (indexFrontTwoWindowHi n d-d-2)/4
  let x := (n:ℝ)*((Numeric.z-Numeric.b:ℚ):ℝ)-(d:ℝ)/3
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*x-1/2 := by
    unfold a b x indexFrontDoubleWindowLo indexFrontTwoWindowHi Mode.cutoff
    push_cast
    ring
  rw [indexFrontDoubleCount_eq]
  change max 0 x-4 ≤ ((2*(Finset.Icc ⌈a⌉ ⌊b⌋).card:ℕ):ℝ)
  rw [Int.card_Icc]
  push_cast
  rcases le_or_gt x 0 with h|h
  · rw [max_eq_left h]
    exact (by norm_num : (0:ℝ)-4 ≤ 0).trans (by positivity)
  · rw [max_eq_right h.le]
    linarith only [h₁,h₂,h₄,hh]

end FibFrame.Gates
