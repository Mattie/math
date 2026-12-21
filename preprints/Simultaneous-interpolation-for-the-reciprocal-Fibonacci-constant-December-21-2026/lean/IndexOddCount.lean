module

public import IndexOddLabels
public import MassOdd

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
open scoped BigOperators
namespace FibFrame.Gates

private theorem odd_bad_card (upper : Bool) (S : Finset ℤ) (d : ℕ) :
    (S.filter (fun t => ¬ oddGuard upper d (2*t+1))).card ≤ 5 := by
  let x := oddBase upper*(d:ℤ)
  let T := Finset.Icc (x/12-2) (x/12+2)
  have hT : T.card = 5 := by
    rw [show T = _ from rfl,Int.card_Icc]
    omega
  rw [← hT]
  apply Finset.card_le_card_of_injOn (fun t : ℤ => 2*t+1) _
    (by intro a _ b _ h; change 2*a+1=2*b+1 at h; omega)
  intro t ht
  have hc := (Finset.mem_filter.mp ht).2
  unfold oddGuard at hc
  change 2*t+1 ∈ T
  rw [show T = _ from rfl,Finset.mem_Icc]
  dsimp only [x]
  omega


theorem oddSlots_lower (upper : Bool) (n d : ℕ) :
    rankRamp Numeric.c (8/3) n d - 8 ≤ (oddSlots upper n d).card := by
  let a := (oddLo upper n d-1)/2
  let b := (oddHi upper d-1)/2
  let x := (n:ℝ)*(Numeric.c:ℝ)-(d:ℝ)/(8/3)
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = x-2 := by unfold a b oddLo oddHi x; ring
  have hR : max 0 x-3 ≤ (oddRaw upper n d).card := by
    change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
    rw [Int.card_Icc]
    rcases le_or_gt x 0 with h|h
    · rw [max_eq_left h]
      exact le_trans (by norm_num : (0:ℝ)-3 ≤ 0) (Nat.cast_nonneg _)
    · rw [max_eq_right h.le]
      linarith only [h₁,h₂,h₄,hh]
  let T := (oddRaw upper n d).filter (fun t => ¬ oddGuard upper d (2*t+1))
  have hT : (T.card:ℝ) ≤ 5 := by exact_mod_cast odd_bad_card upper (oddRaw upper n d) d
  have hs : (oddSlots upper n d).card + T.card = (oddRaw upper n d).card :=
    Finset.card_filter_add_card_filter_not (s:=oddRaw upper n d) _
  have hs' : ((oddSlots upper n d).card:ℝ)+T.card = (oddRaw upper n d).card := by exact_mod_cast hs
  change max 0 x - 8 ≤ _
  linarith only [hT,hR,hs']

def indexThreeLabels (n d : ℕ) (i : IndexCellNumber n) :=
  indexTwoLabels n d i ∪ (oddLabels false n d i ∪ oddLabels true n d i)

theorem indexThreeLabels_subset (n d : ℕ) (i : IndexCellNumber n) :
    indexThreeLabels n d i ⊆ indexMiddleLabels n d i := by
  exact Finset.union_subset (indexTwoLabels_subset _ _ _)
    (Finset.union_subset (oddLabels_subset _ _ _ _) (oddLabels_subset _ _ _ _))

theorem indexThreeLabels_card {n d : ℕ} (hd : 400 < d) (i : IndexCellNumber n) :
    (indexThreeLabels n d i).card =
      (indexTwoLabels n d i).card + ((oddLabels false n d i).card + (oddLabels true n d i).card) := by
  have h₀ : Disjoint (indexTwoLabels n d i) (oddLabels false n d i ∪ oddLabels true n d i) := by
    rw [Finset.disjoint_left]
    rintro ⟨w,s⟩ ha hb
    have hzero := (indexTwoLabels_conditions ha).2.1
    have hone : w%2=1 :=
      (Finset.mem_union.mp hb).elim (fun hb => (oddLabels_mem hb).2.1)
        (fun hb => (oddLabels_mem hb).2.1)
    omega
  have h₁ : Disjoint (oddLabels false n d i) (oddLabels true n d i) := by
    rw [Finset.disjoint_left]
    rintro ⟨w,s⟩ ha hb
    have h₁ := (oddLabels_mem ha).1
    have h₂ := (oddLabels_mem hb).1
    have h₃ : 12*w+24 ≤ (-4+1)*(d:ℤ) := (oddLabels_mem ha).2.2.1
    have hR := congrArg Prod.snd (h₁.symm.trans h₂)
    change (2*(d:ℤ)-4*w).toNat = (6*(d:ℤ)-4*w).toNat at hR
    omega
  rw [indexThreeLabels,Finset.card_union_of_disjoint h₀,Finset.card_union_of_disjoint h₁]

def indexThreeCount (n d : ℕ) := indexMiddleCount n d + ∑ i, (indexThreeLabels n d i).card

theorem indexThreeCount_lower (n d : ℕ) (hd : 400 < d) :
    oddWeight n d - 169 ≤ (indexThreeCount n d:ℝ) := by
  have hc (upper : Bool) : 2*(rankRamp Numeric.c (8/3) n d - 8) ≤
      ((∑ i, (oddLabels upper n d i).card : ℕ):ℝ) := by
    have h := oddLabelCount_ge upper n d hd
    exact le_trans (mul_le_mul_of_nonneg_left (oddSlots_lower upper n d) (by norm_num))
      (by exact_mod_cast h)
  have he : indexThreeCount n d = indexTwoCount n d + (∑ i, (oddLabels false n d i).card) +
      ∑ i, (oddLabels true n d i).card := by
    unfold indexThreeCount indexTwoCount
    simp_rw [indexThreeLabels_card hd, Finset.sum_add_distrib,Nat.add_assoc]
  have htwo : twoWeight n d-137 ≤ (indexTwoCount n d:ℝ) := indexTwoCount_lower n d hd
  rw [he,Nat.cast_add,Nat.cast_add,oddWeight]
  linarith only [hc false,hc true,htwo]

end FibFrame.Gates
