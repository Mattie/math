module

public import IndexTailEightLabels
public import MassCrossRamp

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open FibonacciMassCross (rankRamp)
open scoped BigOperators
namespace FibFrame.Gates

private theorem indexTailEight_bad_card (odd : Bool) (S : Finset ℤ) (d : ℕ) :
    (S.filter (fun t => ¬ indexTailEightGuard d (indexPlusNegLabel odd t))).card ≤ 5 := by
  let x := 8*(d:ℤ)
  let T := Finset.Icc (x/12-2) (x/12+2)
  have hT : T.card = 5 := by
    rw [show T = _ from rfl,Int.card_Icc]
    omega
  rw [← hT]
  apply Finset.card_le_card_of_injOn (indexPlusNegLabel odd) _
    (fun _ _ _ _ h => indexPlusNegLabel_inj odd h)
  intro t ht
  have hc := (Finset.mem_filter.mp ht).2
  unfold indexTailEightGuard at hc
  change indexPlusNegLabel odd t ∈ T
  rw [show T = _ from rfl,Finset.mem_Icc]
  dsimp only [x]
  omega

theorem indexTailEight_slots_lower (odd : Bool) (n d : ℕ) :
    (1/2:ℝ)*rankRamp Numeric.c (8/3) n d-7 ≤ (indexTailEightSlots odd n d).card := by
  let a := (indexTailEightLo n d-indexPlusNegSlotPhase odd)/4
  let b := (indexTailEightHi d-indexPlusNegSlotPhase odd)/4
  let x := (n:ℝ)*(Numeric.c:ℝ)-(d:ℝ)/(8/3)
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = (1/2:ℝ)*x-1 := by
    unfold a b x indexTailEightLo indexTailEightHi indexPlusNegWindowLo Mode.cutoff
    ring
  have hR : (1/2:ℝ)*max 0 x-2 ≤ (indexTailEightRawSlots odd n d).card := by
    change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
    rw [Int.card_Icc]
    rcases le_or_gt x 0 with h|h
    · rw [max_eq_left h]
      exact le_trans (by norm_num : (1/2:ℝ)*0-2 ≤ 0) (Nat.cast_nonneg _)
    · rw [max_eq_right h.le]
      linarith only [h₁,h₂,h₄,hh]
  let T := (indexTailEightRawSlots odd n d).filter (fun t => ¬ indexTailEightGuard d (indexPlusNegLabel odd t))
  have hT : (T.card:ℝ) ≤ 5 := by
    exact_mod_cast indexTailEight_bad_card odd (indexTailEightRawSlots odd n d) d
  have hs : (indexTailEightSlots odd n d).card + T.card = (indexTailEightRawSlots odd n d).card :=
    Finset.card_filter_add_card_filter_not (s:=indexTailEightRawSlots odd n d) _
  have hs' : ((indexTailEightSlots odd n d).card:ℝ)+T.card = (indexTailEightRawSlots odd n d).card := by
    exact_mod_cast hs
  change (1/2:ℝ)*max 0 x-7 ≤ _
  linarith only [hT,hR,hs']

def indexTailEightCount (n d : ℕ) : ℕ := ∑ i, (indexTailEightLabels n d i).card

theorem indexTailEightCount_lower (n d : ℕ) (hd : 0 < d) :
    rankRamp Numeric.c (8/3) n d-14 ≤ (indexTailEightCount n d:ℝ) := by
  unfold indexTailEightCount
  rw [indexTailEightLabelCount_eq n d hd,Fintype.sum_bool]
  by_cases h : d%2=0
  · simp [indexTailEightSigns,h]
    linarith only [indexTailEight_slots_lower true n d]
  · simp [indexTailEightSigns,h]
    linarith only [indexTailEight_slots_lower true n d,indexTailEight_slots_lower false n d]

end FibFrame.Gates
