module

public import IndexPlusLabels
public import MassExterior

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates
open FibonacciMassCross (A₁ A₂ A₃ A₄)

private theorem indexPlus_slots_width (upper : Bool) (n d : ℕ) :
    (indexPlusWindowHi upper n d-1)/2-(indexPlusWindowLo upper n d-1)/2 =
      (n:ℝ)*A₄-(d:ℝ)/24-1 := by
  cases upper <;>
    norm_num [indexPlusWindowHi,indexPlusWindowLo,indexPlusLeft,indexPlusRight,
      indexPlusLeftLayer,indexPlusRightLayer,Mode.cutoff,A₄] <;> ring

theorem indexPlus_slots_lower (upper : Bool) (n d : ℕ) :
    max 0 ((n:ℝ)*A₄-(d:ℝ)/24)-2 ≤ (indexPlusSlots upper n d).card := by
  let a := (indexPlusWindowLo upper n d-1)/2
  let b := (indexPlusWindowHi upper n d-1)/2
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (n:ℝ)*A₄-(d:ℝ)/24-1 := indexPlus_slots_width upper n d
  change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
  rw [Int.card_Icc]
  rcases le_or_gt ((n:ℝ)*A₄-(d:ℝ)/24) 0 with h|h
  · rw [max_eq_left h]
    exact le_trans (by norm_num : (0:ℝ)-2 ≤ 0) (Nat.cast_nonneg _)
  · rw [max_eq_right h.le]
    linarith only [h₁,h₂,h₄,hh]

def indexExteriorLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  indexLabels n d i ∪ indexPlusLabels n d i

def indexExteriorCount (n d : ℕ) : ℕ := ∑ i, (indexExteriorLabels n d i).card

theorem indexExteriorLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d)
    (P : IndexPivotData) (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexExteriorLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  rcases Finset.mem_union.mp ha with ha|ha
  · exact indexLabels_charged h P hp hd i a ha
  · exact indexPlusLabels_charged h hd i a ha

theorem indexExteriorLabels_separated {d n : ℕ} (hd : 0 < d)
    (i : IndexCellNumber n) (a b : IndexLabel) (ha : a ∈ indexExteriorLabels n d i)
    (hb : b ∈ indexExteriorLabels n d i) (hne : a ≠ b) : indexLabelSeparated d a b := by
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact indexLabels_separated hd i a b ha hb hne
  · apply Or.inl
    intro h
    exact indexPlusLabels_old hd i b a hb ha (by rwa [← neg_sub, dvd_neg])
  · exact Or.inl (indexPlusLabels_old hd i a b ha hb)
  · exact indexPlusLabels_separated hd i a b ha hb hne

theorem indexExteriorCount_eq (n d : ℕ) (hd : 0 < d) :
    indexExteriorCount n d = indexLabelCount n d +
      (2*(indexPlusSlots false n d).card + 2*(indexPlusSlots true n d).card) := by
  unfold indexExteriorCount indexExteriorLabels indexLabelCount
  simp_rw [Finset.card_union_of_disjoint (indexPlusLabels_disjoint hd _).symm]
  rw [Finset.sum_add_distrib,indexPlusLabelCount_eq n d hd,Fintype.sum_bool]
  ring

theorem indexExteriorCount_lower (n d : ℕ) (hd : 0 < d) :
    6*max 0 ((n:ℝ)*A₁-(d:ℝ)/12)+(1/2:ℝ)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24)+
      2*max 0 ((n:ℝ)*A₃-(d:ℝ)/8)+4*max 0 ((n:ℝ)*A₄-(d:ℝ)/24)-108 ≤
      (indexExteriorCount n d:ℝ) := by
  rw [indexExteriorCount_eq n d hd]
  push_cast
  linarith only [indexLabelCount_lower n d hd,indexPlus_slots_lower false n d,indexPlus_slots_lower true n d]

end FibFrame.Gates
