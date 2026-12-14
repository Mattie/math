module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-! # Digit sums in the low-degree range -/

namespace Expo.Degree

private lemma binary_growth (k : ℕ) : k * k + k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hk : k ≤ k * k := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

private lemma ternary_growth (a : ℕ) : a * a + a + 1 ≤ 3 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

/-- The quadratic growth estimates absorb the digit-sum loss through degree
`a + 1`. In base two the first digit decomposition saves one extra unit. -/
theorem arithmetic {p a : ℕ} (hp : p.Prime) (ha : (if p = 2 then 1 else 0) < a) :
    a + 2 ≤ p ^ a ∧ ∀ j < a + 2,
      (a - (if p = 2 then 1 else 0)) * ((Nat.digits p j).sum - 1) ≤
        (p - 1) * (p ^ a - j) := by
  by_cases h : p = 2
  · subst p
    simp only [ite_true] at ha ⊢
    cases a with
    | zero => omega
    | succ k =>
      have hk : k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
      have hg := binary_growth k
      refine ⟨by omega, ?_⟩
      intro j hj
      have hd : (Nat.digits 2 j).sum - 1 ≤ k := by
        by_cases hj₀ : j = 0
        · simp [hj₀]
        rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hj₀), List.sum_cons]
        have := Nat.digit_sum_le 2 (j / 2)
        omega
      rw [Nat.succ_sub_one, show 2 - 1 = 1 by rfl, Nat.one_mul]
      exact (Nat.mul_le_mul_left k hd).trans (by omega)
  · simp only [ite_eq_right h, Nat.sub_zero] at ha ⊢
    have hp₃ : 3 ≤ p := by
      have := hp.two_le
      omega
    have hg := (ternary_growth a).trans (Nat.pow_le_pow_left hp₃ a)
    have ha₂ : a ≤ a * a := Nat.le_mul_of_pos_right a ha
    refine ⟨by omega, ?_⟩
    intro j hj
    have hd : (Nat.digits p j).sum - 1 ≤ a := by
      have := Nat.digit_sum_le p j
      omega
    exact (Nat.mul_le_mul_left a hd).trans ((show a * a ≤ p ^ a - j by omega).trans
      (Nat.le_mul_of_pos_left _ (by omega)))

end Expo.Degree
