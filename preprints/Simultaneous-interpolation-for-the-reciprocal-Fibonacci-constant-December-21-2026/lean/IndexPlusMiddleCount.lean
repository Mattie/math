module

public import IndexPlusMiddleLabels
public import MassMiddle

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates
open FibonacciMassCross (A₁ A₂ A₃ A₄ A₅)

private theorem indexPlusMiddle_bad_card (odd : Bool) (S : Finset ℤ) (d : ℕ) :
    (S.filter (fun t => ¬ indexPlusMiddleGuard d (indexPlusNegLabel odd t))).card ≤ 5 := by
  let x := 15*(d:ℤ)
  let T := Finset.Icc (x/12-2) (x/12+2)
  have hT : T.card = 5 := by
    rw [show T = _ from rfl,Int.card_Icc]
    omega
  rw [← hT]
  apply Finset.card_le_card_of_injOn (indexPlusNegLabel odd) _
    (fun _ _ _ _ h => indexPlusNegLabel_inj odd h)
  intro t ht
  have hc := (Finset.mem_filter.mp ht).2
  unfold indexPlusMiddleGuard at hc
  change indexPlusNegLabel odd t ∈ T
  rw [show T = _ from rfl,Finset.mem_Icc]
  dsimp only [x]
  omega

private theorem indexPlusMiddle_min_ramp (x y : ℝ) :
    max 0 x - max 0 (x-y) ≤ max 0 (min x y) := by
  rcases le_or_gt x y with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),min_eq_left h,sub_zero]
  · rw [max_eq_right (sub_nonneg.mpr h.le),min_eq_right h.le]
    rcases le_or_gt x 0 with hx|hx
    · rw [max_eq_left hx]
      exact (sub_nonpos.mpr (sub_nonneg.mpr h.le)).trans (le_max_left _ _)
    · rw [max_eq_right hx.le]
      linarith only [le_max_right (0:ℝ) y]

theorem indexPlusMiddle_slots_lower (odd : Bool) (n d : ℕ) :
    (1/2:ℝ)*max 0 ((n:ℝ)*A₅-(d:ℝ)/8)-
      (1/2:ℝ)*max 0 ((n:ℝ)*(Numeric.a:ℝ)-(d:ℝ)/24)-7 ≤ (indexPlusMiddleSlots odd n d).card := by
  let a := (indexPlusNegWindowLo n d-indexPlusNegSlotPhase odd)/4
  let b := (indexPlusMiddleWindowHi n d-indexPlusNegSlotPhase odd)/4
  let x := (n:ℝ)*A₅-(d:ℝ)/8
  let y := (n:ℝ)*(Numeric.c:ℝ)-(d:ℝ)/12
  have hXY : x-y = (n:ℝ)*(Numeric.a:ℝ)-(d:ℝ)/24 := by
    unfold x y A₅
    push_cast
    ring
  have hMin := indexPlusMiddle_min_ramp x y
  rw [hXY] at hMin
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*min x y-1/2 := by
    unfold a b indexPlusNegWindowLo indexPlusMiddleWindowHi Mode.cutoff x y A₅
    push_cast
    let u := (16:ℝ)*d/12
    let v := (15:ℝ)*d/12+2*(Numeric.a:ℝ)*n
    rcases le_or_gt u v with H|H
    · rw [min_eq_left H,min_eq_right (show (n:ℝ)*(Numeric.c:ℝ)-d/12 ≤ _ by dsimp [u,v] at H; linarith)]
      ring
    · rw [min_eq_right H.le,min_eq_left (show (n:ℝ)*((Numeric.a:ℝ)+Numeric.c)-d/8 ≤ _ by dsimp [u,v] at H; linarith)]
      ring
  have hR : (1/2:ℝ)*max 0 (min x y)-2 ≤ (indexPlusMiddleRawSlots odd n d).card := by
    change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
    rw [Int.card_Icc]
    rcases le_or_gt (min x y) 0 with h|h
    · rw [max_eq_left h]
      exact le_trans (by norm_num : (1/2:ℝ)*0-2 ≤ 0) (Nat.cast_nonneg _)
    · rw [max_eq_right h.le]
      linarith only [h₁,h₂,h₄,hh]
  let T := (indexPlusMiddleRawSlots odd n d).filter (fun t => ¬ indexPlusMiddleGuard d (indexPlusNegLabel odd t))
  have hT : (T.card:ℝ) ≤ 5 := by
    exact_mod_cast indexPlusMiddle_bad_card odd (indexPlusMiddleRawSlots odd n d) d
  have hs : (indexPlusMiddleSlots odd n d).card + T.card = (indexPlusMiddleRawSlots odd n d).card :=
    Finset.card_filter_add_card_filter_not (s:=indexPlusMiddleRawSlots odd n d) _
  have hs' : ((indexPlusMiddleSlots odd n d).card:ℝ)+T.card = (indexPlusMiddleRawSlots odd n d).card := by
    exact_mod_cast hs
  linarith only [hT,hR,hs',hMin]

def indexMiddleLabels (n d : ℕ) (i : IndexCellNumber n) : Finset IndexLabel :=
  indexExteriorLabels n d i ∪ indexPlusMiddleLabels n d i

def indexMiddleCount (n d : ℕ) : ℕ := ∑ i, (indexMiddleLabels n d i).card

theorem indexMiddleLabels_charged {p e d n : ℕ} (h : IndexRootParameters p e d)
    (P : IndexPivotData) (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d)
    (i : IndexCellNumber n) (a : IndexLabel) (ha : a ∈ indexMiddleLabels n d i) :
    IndexCharged (indexCells n) i p e d a := by
  rcases Finset.mem_union.mp ha with ha|ha
  · exact indexExteriorLabels_charged h P hp hd i a ha
  · exact indexPlusMiddleLabels_charged h P hp hd i a ha

theorem indexPlusMiddleLabels_exterior {d n : ℕ} (hd : 0 < d) (i : IndexCellNumber n)
    (a b : IndexLabel) (ha : a ∈ indexPlusMiddleLabels n d i) (hb : b ∈ indexExteriorLabels n d i) :
    ¬ (2*(d:ℤ)) ∣ a.1-b.1 := by
  rcases Finset.mem_union.mp hb with hb|hb
  · exact indexPlusMiddleLabels_old hd i a b ha hb
  · exact (indexPlusMiddleLabels_not_plus i a b ha hb).elim

theorem indexMiddleLabels_separated {d n : ℕ} (hd : 0 < d)
    (i : IndexCellNumber n) (a b : IndexLabel) (ha : a ∈ indexMiddleLabels n d i)
    (hb : b ∈ indexMiddleLabels n d i) (hne : a ≠ b) : indexLabelSeparated d a b := by
  rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
  · exact indexExteriorLabels_separated hd i a b ha hb hne
  · apply Or.inl
    intro h
    exact indexPlusMiddleLabels_exterior hd i b a hb ha (by rwa [← neg_sub,dvd_neg])
  · exact Or.inl (indexPlusMiddleLabels_exterior hd i a b ha hb)
  · exact indexPlusMiddleLabels_separated hd i a b ha hb hne

theorem indexMiddleCount_eq (n d : ℕ) (hd : 0 < d) :
    indexMiddleCount n d = indexExteriorCount n d +
      ((indexPlusMiddleSlots false n d).card + 2*(indexPlusMiddleSlots true n d).card) := by
  unfold indexMiddleCount indexMiddleLabels indexExteriorCount
  simp_rw [Finset.card_union_of_disjoint (indexPlusMiddleLabels_disjoint hd _).symm]
  rw [Finset.sum_add_distrib,indexPlusMiddleLabelCount_eq n d hd]

theorem indexMiddleCount_lower (n d : ℕ) (hd : 0 < d) :
    6*max 0 ((n:ℝ)*A₁-(d:ℝ)/12)+(1/2:ℝ)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24)+
      2*max 0 ((n:ℝ)*A₃-(d:ℝ)/8)+4*max 0 ((n:ℝ)*A₄-(d:ℝ)/24)+
      (3/2:ℝ)*max 0 ((n:ℝ)*A₅-(d:ℝ)/8)-(3/2:ℝ)*max 0 ((n:ℝ)*(Numeric.a:ℝ)-(d:ℝ)/24)-129 ≤
      (indexMiddleCount n d:ℝ) := by
  rw [indexMiddleCount_eq n d hd]
  push_cast
  linarith only [indexExteriorCount_lower n d hd,indexPlusMiddle_slots_lower false n d,
    indexPlusMiddle_slots_lower true n d]

end FibFrame.Gates
