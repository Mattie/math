module

public import IndexPlusNegLabels
public import MassExterior2

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates
open FibonacciMassCross (A₁ A₂ A₃ A₄)

theorem indexPlusNeg_slots_lower (odd : Bool) (n d : ℕ) :
    (1/2:ℝ)*max 0 ((n:ℝ)*(Numeric.c:ℝ)-(d:ℝ)/8)-2 ≤ (indexPlusNegSlots odd n d).card := by
  let a := (indexPlusNegWindowLo n d-indexPlusNegSlotPhase odd)/4
  let b := (indexPlusNegWindowHi d-indexPlusNegSlotPhase odd)/4
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*((n:ℝ)*(Numeric.c:ℝ)-(d:ℝ)/8)-1/2 := by
    unfold a b indexPlusNegWindowLo indexPlusNegWindowHi Mode.cutoff
    ring
  change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
  rw [Int.card_Icc]
  rcases le_or_gt ((n:ℝ)*(Numeric.c:ℝ)-(d:ℝ)/8) 0 with h|h
  · rw [max_eq_left h]
    exact le_trans (by norm_num : (1/2:ℝ)*0-2 ≤ 0) (Nat.cast_nonneg _)
  · rw [max_eq_right h.le]
    linarith only [h₁,h₂,h₄,hh]

def indexExtendedLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  indexExteriorLabels n d i ∪ indexPlusNegLabels n d i

def indexExtendedCount (n d : ℕ) : ℕ := ∑ i, (indexExtendedLabels n d i).card

theorem indexExtendedLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d)
    (P : IndexPivotData) (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexExtendedLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  rcases Finset.mem_union.mp ha with ha|ha
  · exact indexExteriorLabels_charged h P hp hd i a ha
  · exact indexPlusNegLabels_charged h hd i a ha

theorem indexPlusNegLabels_exterior {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexPlusNegLabels n d i) (hb : b ∈ indexExteriorLabels n d i) :
    ¬ (2*(d:ℤ)) ∣ a.1-b.1 := by
  rcases Finset.mem_union.mp hb with hb|hb
  · exact indexPlusNegLabels_old hd i a b ha hb
  · exact (indexPlusNegLabels_not_plus i a b ha hb).elim

theorem indexExtendedLabels_separated {d n : ℕ} (hd : 0 < d)
    (i : IndexCellNumber n) (a b : IndexLabel) (ha : a ∈ indexExtendedLabels n d i)
    (hb : b ∈ indexExtendedLabels n d i) (hne : a ≠ b) : indexLabelSeparated d a b := by
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact indexExteriorLabels_separated hd i a b ha hb hne
  · apply Or.inl
    intro h
    exact indexPlusNegLabels_exterior hd i b a hb ha (by rwa [← neg_sub,dvd_neg])
  · exact Or.inl (indexPlusNegLabels_exterior hd i a b ha hb)
  · exact indexPlusNegLabels_separated hd i a b ha hb hne

theorem indexExtendedCount_eq (n d : ℕ) (hd : 0 < d) :
    indexExtendedCount n d = indexExteriorCount n d +
      ((indexPlusNegSlots false n d).card + 2*(indexPlusNegSlots true n d).card) := by
  unfold indexExtendedCount indexExtendedLabels indexExteriorCount
  simp_rw [Finset.card_union_of_disjoint (indexPlusNegLabels_disjoint hd _).symm]
  rw [Finset.sum_add_distrib,indexPlusNegLabelCount_eq n d hd]

theorem indexExtendedCount_lower (n d : ℕ) (hd : 0 < d) :
    6*max 0 ((n:ℝ)*A₁-(d:ℝ)/12)+(1/2:ℝ)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24)+
      2*max 0 ((n:ℝ)*A₃-(d:ℝ)/8)+4*max 0 ((n:ℝ)*A₄-(d:ℝ)/24)+
      (3/2:ℝ)*max 0 ((n:ℝ)*(Numeric.c:ℝ)-(d:ℝ)/8)-114 ≤
      (indexExtendedCount n d:ℝ) := by
  rw [indexExtendedCount_eq n d hd]
  push_cast
  linarith only [indexExteriorCount_lower n d hd,indexPlusNeg_slots_lower false n d,
    indexPlusNeg_slots_lower true n d]

end FibFrame.Gates
