module

public import IndexTwoCountLabels
public import MassTwo

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open FibonacciMassCross (A₁ A₂ A₃ A₄ A₅ A₆)
open scoped BigOperators
namespace FibFrame.Gates

private theorem indexTwo_min_ramp (x y : ℝ) :
    max 0 x - max 0 (x-y) ≤ max 0 (min x y) := by
  rcases le_or_gt x y with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),min_eq_left h,sub_zero]
  · rw [max_eq_right (sub_nonneg.mpr h.le),min_eq_right h.le]
    rcases le_or_gt x 0 with hx|hx
    · rw [max_eq_left hx]
      exact (sub_nonpos.mpr (sub_nonneg.mpr h.le)).trans (le_max_left _ _)
    · rw [max_eq_right hx.le]
      linarith only [le_max_right (0:ℝ) y]

theorem indexTwo_slots_lower (n d : ℕ) :
    max 0 ((n:ℝ)*A₆-(d:ℝ)/4)-max 0 ((n:ℝ)*(Numeric.u:ℝ)-(d:ℝ)/8)-4 ≤
      (indexTwoSlots n d).card := by
  let a := indexTwoWindowLo n d/2
  let b := indexTwoWindowHi n d/2
  let x := (n:ℝ)*A₆-(d:ℝ)/4
  let y := (n:ℝ)*(Numeric.c:ℝ)-(d:ℝ)/8
  have hXY : x-y = (n:ℝ)*(Numeric.u:ℝ)-(d:ℝ)/8 := by
    unfold x y A₆
    push_cast
    ring
  have hMin := indexTwo_min_ramp x y
  rw [hXY] at hMin
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = min x y-2 := by
    unfold a b indexTwoWindowLo indexTwoWindowHi Mode.cutoff x y A₆
    push_cast
    let lo := (d:ℝ)/4
    let hi := 2*(Numeric.u:ℝ)*n
    rcases le_or_gt lo hi with H|H
    · rw [min_eq_left H,min_eq_right (show (n:ℝ)*(Numeric.c:ℝ)-d/8 ≤ _ by
        dsimp [lo,hi] at H
        linarith only [H])]
      ring
    · rw [min_eq_right H.le,min_eq_left (show (n:ℝ)*((Numeric.c:ℝ)+Numeric.u)-d/4 ≤ _ by
        dsimp [lo,hi] at H
        linarith only [H])]
      ring
  have hR : max 0 (min x y)-3 ≤ (indexTwoRawSlots n d).card := by
    change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
    rw [Int.card_Icc]
    rcases le_or_gt (min x y) 0 with h|h
    · rw [max_eq_left h]
      exact le_trans (by norm_num : (0:ℝ)-3 ≤ 0) (Nat.cast_nonneg _)
    · rw [max_eq_right h.le]
      linarith only [h₁,h₂,h₄,hh]
  have hErase : (indexTwoRawSlots n d).card ≤ (indexTwoSlots n d).card + 1 := by
    unfold indexTwoSlots
    by_cases h : (0:ℤ) ∈ indexTwoRawSlots n d
    · have he := Finset.card_erase_add_one h
      omega
    · simp [Finset.erase_eq_of_notMem h]
  have hErase' : ((indexTwoRawSlots n d).card:ℝ) ≤ (indexTwoSlots n d).card + 1 := by
    exact_mod_cast hErase
  linarith only [hR,hErase',hMin]

/-- The new labels already count once in `indexMiddleCount`, and add one
further copy here to account for the second charged primary power. -/
def indexTwoCount (n d : ℕ) : ℕ := indexMiddleCount n d + ∑ i, (indexTwoLabels n d i).card

theorem indexTwoCount_lower (n d : ℕ) (hd : 400 < d) :
    6*max 0 ((n:ℝ)*A₁-(d:ℝ)/12)+(1/2:ℝ)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24)+
      2*max 0 ((n:ℝ)*A₃-(d:ℝ)/8)+4*max 0 ((n:ℝ)*A₄-(d:ℝ)/24)+
      (3/2:ℝ)*max 0 ((n:ℝ)*A₅-(d:ℝ)/8)-(3/2:ℝ)*max 0 ((n:ℝ)*(Numeric.a:ℝ)-(d:ℝ)/24)+
      2*max 0 ((n:ℝ)*A₆-(d:ℝ)/4)-2*max 0 ((n:ℝ)*(Numeric.u:ℝ)-(d:ℝ)/8)-137 ≤
        (indexTwoCount n d:ℝ) := by
  have hc : 2*((indexTwoSlots n d).card:ℝ) ≤ ((∑ i, (indexTwoLabels n d i).card : ℕ):ℝ) := by
    exact_mod_cast indexTwo_labelCount_ge n d hd
  unfold indexTwoCount
  rw [Nat.cast_add]
  linarith only [indexMiddleCount_lower n d (by omega),indexTwo_slots_lower n d,hc]

end FibFrame.Gates
