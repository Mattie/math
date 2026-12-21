module

public import IndexThirdLabels
public import MassThird

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing FibonacciMassCross
namespace FibFrame.Gates

theorem thirdSlots_lower (upper : Bool) (n d : ℕ) :
    rankRamp Numeric.c (12/11) n d - 3 ≤ (thirdSlots upper n d).card := by
  let a := (oddLo upper n d-1)/2
  let b := (thirdHi upper d-1)/2
  let x := (n:ℝ)*(Numeric.c:ℝ)-(d:ℝ)/(12/11)
  have h₁ := Int.ceil_lt_add_one a
  have h₂ := Int.sub_one_lt_floor b
  have h₃ : (⌊b⌋+1-⌈a⌉:ℤ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℤ) := by omega
  have h₄ : (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) ≤ ((⌊b⌋+1-⌈a⌉:ℤ).toNat:ℝ) := by exact_mod_cast h₃
  have hh : b-a = x-2 := by unfold a b oddLo thirdHi x; ring
  have hR : max 0 x-3 ≤ (thirdSlots upper n d).card := by
    change _ ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card:ℝ)
    rw [Int.card_Icc]
    rcases le_or_gt x 0 with h|h
    · rw [max_eq_left h]
      exact le_trans (by norm_num : (0:ℝ)-3 ≤ 0) (Nat.cast_nonneg _)
    · rw [max_eq_right h.le]
      linarith only [h₁,h₂,h₄,hh]
  exact hR

theorem indexThirdLabels_card {n d : ℕ} (hd : 400 < d) (i : IndexCellNumber n) :
    (indexThirdLabels n d i).card = (thirdLabels false n d i).card + (thirdLabels true n d i).card := by
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  rintro ⟨w,s⟩ ha hb
  have h₁ := (oddLabels_mem (Finset.mem_filter.mp ha).1).1
  have h₂ := (oddLabels_mem (Finset.mem_filter.mp hb).1).1
  have h₃ : 12*w+24 ≤ (-4-12)*(d:ℤ) := (Finset.mem_filter.mp ha).2
  have hR := congrArg Prod.snd (h₁.symm.trans h₂)
  change (2*(d:ℤ)-4*w).toNat = (6*(d:ℤ)-4*w).toNat at hR
  omega

def indexThirdCount (n d : ℕ) := indexThreeCount n d + ∑ i, (indexThirdLabels n d i).card

theorem indexThirdCount_lower (n d : ℕ) (hd : 400 < d) :
    thirdWeight n d - 181 ≤ (indexThirdCount n d:ℝ) := by
  have hc (upper : Bool) : 2*(rankRamp Numeric.c (12/11) n d - 3) ≤
      ((∑ i, (thirdLabels upper n d i).card : ℕ):ℝ) := by
    have h := thirdLabelCount_ge upper n d hd
    exact le_trans (mul_le_mul_of_nonneg_left (thirdSlots_lower upper n d) (by norm_num))
      (by exact_mod_cast h)
  have he : indexThirdCount n d = indexThreeCount n d + ((∑ i, (thirdLabels false n d i).card) +
      ∑ i, (thirdLabels true n d i).card) := by
    unfold indexThirdCount
    simp_rw [indexThirdLabels_card hd,Finset.sum_add_distrib]
  have h₀ := indexThreeCount_lower n d hd
  rw [he,Nat.cast_add,Nat.cast_add,thirdWeight]
  linarith only [hc false,hc true,h₀]

end FibFrame.Gates
