module

public import IntervalLift

@[expose] public section

/-! Extract the actual square and cubic rows from a clean normalized power. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart
open Erdos406Runs.FirstZeroLow Erdos406Runs.FirstZeroPowers

private lemma clean_slice {k p n : ℕ} {z : ℤ}
    (h : CleanTo k z) (hn : p+n ≤ k) : CleanTo n (z/3^p) := by
  apply clean_at
  intro i hi
  rw [bit, Int.ediv_ediv_of_nonneg (pos3i p).le, ← pow_add]
  exact h.bit_le (p+i) (by omega)

/-- The square and cubic rows can be extracted with the outgoing carry
retained. The base cubic block is the actual quotient of row zero. -/
theorem power_blocks_with_carry {a e J n : ℕ} {x Z : ℤ}
    (ha : 1 ≤ a) (hp : AtPower a e x)
    (clean : ∀ j ≤ J, CleanTo (height a+n) (actual a e j))
    (hn : n ≤ a) (hZ : Z = actual a e 0 / 3^a % 3^(a-1)) :
    let z := actual a e 0 / 3^height a
    (∀ j ≤ J, CleanTo (a-1) (Z+aa j*x^2)) ∧
      ∀ j ≤ J, CleanTo n (upperRow j x Z z + (Z+aa j*x^2)/3^(a-1)) := by
  obtain ⟨U,_,hrow⟩ := rowsOfPower ha hp
  let X := U % 3^a
  let Y := U / 3^a % 3^(a-1)
  let z₀ := U / 3^a / 3^(a-1)
  have hU : U = X + 3^a * (Y + 3^(a-1)*z₀) := by
    dsimp only [X,Y,z₀]
    rw [Nat.mod_add_div,Nat.mod_add_div]
  have h0 : actual a e 0 = (U : ℤ) := by
    rw [hrow]
    unfold normalized
    rw [Nat.pow_zero,Nat.pow_one,Nat.add_sub_cancel_left,Nat.add_zero,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  have hx : x = (X : ℤ) := by
    rw [← hp.2.2,h0]
    exact_mod_cast (show U % 3^a = X from rfl)
  have hY : Z = (Y : ℤ) := by
    rw [hZ,h0]
    exact_mod_cast (show U / 3^a % 3^(a-1) = Y from rfl)
  have hz : actual a e 0 / 3^height a = (z₀ : ℤ) := by
    rw [h0,height,pow_add,← Int.ediv_ediv_of_nonneg (pos3i a).le]
    exact_mod_cast (show U / 3^a / 3^(a-1) = z₀ from rfl)
  have hX₀ : 0 ≤ x := by rw [hx]; positivity
  have hXlt : x < (3:ℤ)^a := by
    rw [hx]
    exact_mod_cast Nat.mod_lt U (Nat.pow_pos (by decide : 0 < 3))
  have hr (j : ℕ) : ∃ r : ℤ, actual a e j / 3^a =
      (Z+aa j*x^2)+3^(a-1)*(upperRow j x Z z₀+3^a*r) := by
    obtain ⟨r,he⟩ := blockExpansion ha hU j
    refine ⟨r,?_⟩
    have eq : actual a e j =
        x+3^a*((Z+aa j*x^2)+3^(a-1)*(upperRow j x Z z₀+3^a*(r:ℤ))) := by
      rw [hrow,he,hx,hY]
      unfold upperRow aa F
      push_cast
      ring
    rw [eq,Int.add_mul_ediv_left _ _ (pos3i a).ne',Int.ediv_eq_zero_of_lt hX₀ hXlt,zero_add]
  dsimp only
  rw [hz]
  constructor
  · intro j hj
    obtain ⟨r,he⟩ := hr j
    have hs := clean_slice (p := a) (n := a-1) (clean j hj)
      (by rw [height]; omega)
    rw [he] at hs
    simpa only [CleanTo, Int.add_mul_emod_self_left] using hs
  · intro j hj
    obtain ⟨r,he⟩ := hr j
    have hc := clean_slice (p := height a) (n := n) (clean j hj) le_rfl
    rw [height, pow_add,← Int.ediv_ediv_of_nonneg (pos3i a).le,he,
      Int.add_mul_ediv_left _ _ (pos3i (a-1)).ne'] at hc
    have hm : upperRow j x Z z₀+3^a*r ≡ upperRow j x Z z₀ [ZMOD (3:ℤ)^n] :=
      Int.ModEq.of_dvd (pow_dvd_pow _ hn) (Int.add_mul_emod_self_left ..)
    have hm' := hm.add_left ((Z+aa j*x^2)/3^(a-1))
    unfold CleanTo at hc ⊢
    rw [hm',add_comm] at hc
    exact hc

/-- Carry terms invisible at the observed width can be discarded. -/
theorem power_blocks_no_visible_carry {a e J n : ℕ} {x Z : ℤ}
    (ha : 1 ≤ a) (hp : AtPower a e x)
    (clean : ∀ j ≤ J, CleanTo (height a+n) (actual a e j))
    (hn : n ≤ a) (hZ : Z = actual a e 0 / 3^a % 3^(a-1))
    (nc : ∀ j ≤ J, (Z+aa j*x^2)/3^(a-1) ≡ 0 [ZMOD (3:ℤ)^n]) :
    ∃ z : ℤ, (∀ j ≤ J, CleanTo (a-1) (Z+aa j*x^2)) ∧
      ∀ j ≤ J, CleanTo n (upperRow j x Z z) := by
  obtain ⟨hS,hC⟩ := power_blocks_with_carry ha hp clean hn hZ
  refine ⟨actual a e 0 / 3^height a,hS,fun j hj => ?_⟩
  have hm := (nc j hj).add_left (upperRow j x Z (actual a e 0 / 3^height a))
  have hc := hC j hj
  unfold CleanTo at hc ⊢
  rw [hm,add_zero] at hc
  exact hc

/-- With no outgoing carry the clean cubic rows contain just the upper-row
expressions from the block expansion. -/
theorem power_blocks_no_carry {a e J n : ℕ} {x Z : ℤ}
    (ha : 1 ≤ a) (hp : AtPower a e x)
    (clean : ∀ j ≤ J, CleanTo (height a+n) (actual a e j))
    (hn : n ≤ a) (hZ : Z = actual a e 0 / 3^a % 3^(a-1))
    (nc : ∀ j ≤ J, Z+aa j*x^2 < 3^(a-1)) :
    ∃ z : ℤ, (∀ j ≤ J, CleanTo (a-1) (Z+aa j*x^2)) ∧
      ∀ j ≤ J, CleanTo n (upperRow j x Z z) := by
  apply power_blocks_no_visible_carry ha hp clean hn hZ
  intro j hj
  have hZ₀ : 0 ≤ Z := by rw [hZ]; exact Int.emod_nonneg _ (pos3i (a-1)).ne'
  have hA : 0 ≤ aa j := by unfold aa; positivity
  rw [Int.ediv_eq_zero_of_lt (add_nonneg hZ₀ (mul_nonneg hA (sq_nonneg _))) (nc j hj)]

/-- A single magnitude bound on the last square term ensures no outgoing carry. -/
theorem power_blocks_of_small_square {a e J n : ℕ} {x Z : ℤ}
    (ha : 1 ≤ a) (hp : AtPower a e x)
    (clean : ∀ j ≤ J, CleanTo (height a+n) (actual a e j))
    (hn : n ≤ a) (hZ : Z = actual a e 0 / 3^a % 3^(a-1))
    (small : 2*aa J*x^2 ≤ 3^(a-1)) :
    ∃ z : ℤ, (∀ j ≤ J, CleanTo (a-1) (Z+aa j*x^2)) ∧
      ∀ j ≤ J, CleanTo n (upperRow j x Z z) := by
  apply power_blocks_no_carry ha hp clean hn hZ
  have h0 := (power_blocks_with_carry ha hp clean hn hZ).1 0 (Nat.zero_le J)
  have hZclean : CleanTo (a-1) Z := by simpa [show aa 0 = 0 by rfl] using h0
  have hZ₀ : 0 ≤ Z := by rw [hZ]; exact Int.emod_nonneg _ (pos3i (a-1)).ne'
  have hZlt : Z < (3:ℤ)^(a-1) := by rw [hZ]; exact Int.emod_lt_of_pos _ (pos3i (a-1))
  have hZword : Word (a-1) Z := by
    unfold CleanTo at hZclean
    rwa [Int.emod_eq_of_lt hZ₀ hZlt] at hZclean
  have hZhalf := hZword.half
  intro j hj
  have ha₁ : aa j ≤ aa J := by
    have hpow := pow_le_pow_right₀ (show (1:ℤ) ≤ 3 by decide) hj
    have h₁ := two j
    have h₂ := two J
    omega
  have hs : 2*aa j*x^2 ≤ 2*aa J*x^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha₁ (by decide)) (sq_nonneg _)
  linarith only [hZhalf, hs, small]

end Erdos406Runs.Intervals.Long.Gap
