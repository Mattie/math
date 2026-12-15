module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# Reduction of indices for split frequencies

The relation at exponents `p ^ 2` and `p` moves each higher digit unit to
the position of `p`. Their number `B` need not be a digit. Before carrying,
the sum `B + A` is the original digit sum, where `A` is the units digit.
-/

namespace Expo.SplitDigits

variable {p B A : ℕ}

/-- Separating the units digit, including at zero. -/
theorem sum_div_mod (hp : p.Prime) (j : ℕ) :
    (Nat.digits p j).sum = (Nat.digits p (j / p)).sum + j % p := by
  by_cases hj : j = 0
  · simp [hj]
  rw [Nat.digits_def' hp.one_lt (Nat.pos_of_ne_zero hj), List.sum_cons, Nat.add_comm]

/-- The leading coefficient may have several digits. -/
theorem sum_mul_add (hp : p.Prime) (B : ℕ) (hA : A < p) :
    (Nat.digits p (B * p + A)).sum = (Nat.digits p B).sum + A := by
  by_cases hz : A = 0 ∧ B = 0
  · simp [hz.1, hz.2]
  rw [Nat.mul_comm B p, Nat.add_comm, Nat.digits_add p hp.one_lt A B hA (by omega),
    List.sum_cons, Nat.add_comm]

/-- If no carrying occurs, the resulting digit sum is exactly `B + A`. -/
theorem sum_two (hp : p.Prime) (hB : B < p) (hA : A < p) :
    (Nat.digits p (B * p + A)).sum = B + A := by
  rw [sum_mul_add hp B hA]
  by_cases h : B = 0
  · simp [h]
  simp [Nat.digits_of_lt p B h hB]

/-- Compress the digits of a multiple of `p`, leaving the offset untouched. -/
theorem compress_multiple {V : Type*} (hp : p.Prime) (φ : ℕ → V)
    (hφ : ∀ k r : ℕ, φ (k * p ^ 2 + r) = φ (k * p + r)) (k r : ℕ) :
    φ (k * p + r) = φ ((Nat.digits p k).sum * p + r) := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    by_cases hk : k = 0
    · simp [hk]
    have hlt : k / p < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) hp.one_lt
    calc
      φ (k * p + r) = φ (k / p * p ^ 2 + (k % p * p + r)) := by
        rw [sq, ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul, Nat.div_add_mod']
      _ = φ (k / p * p + (k % p * p + r)) := hφ _ _
      _ = φ ((Nat.digits p (k / p)).sum * p + (k % p * p + r)) := ih _ hlt _
      _ = φ ((Nat.digits p k).sum * p + r) := by
        rw [sum_div_mod hp k, Nat.add_mul, Nat.add_assoc]

/-- One choice of `B,A` works simultaneously for every function with the
given relation. We keep the bound on `A` even when `B` is large. -/
theorem compress (hp : p.Prime) (j : ℕ) :
    ∃ B A : ℕ, B * p + A ≤ j ∧ A < p ∧ (Nat.digits p j).sum = B + A ∧
      ∀ {V : Type*} (φ : ℕ → V), (∀ k r : ℕ, φ (k * p ^ 2 + r) = φ (k * p + r)) →
        φ j = φ (B * p + A) := by
  refine ⟨(Nat.digits p (j / p)).sum, j % p, ?_, Nat.mod_lt j hp.pos,
    sum_div_mod hp j, ?_⟩
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.digit_sum_le p (j / p))) _).trans_eq
      (Nat.div_add_mod' j p)
  · intro V φ hφ
    exact (congrArg φ (Nat.div_add_mod' j p).symm).trans (compress_multiple hp φ hφ _ _)

/-- Below digit sum `p`, compression preserves the digit sum and places
the index in the range of two-digit numbers, including zero. -/
theorem compress_of_sum_lt {V : Type*} (hp : p.Prime) (j : ℕ) (φ : ℕ → V)
    (hφ : ∀ k r : ℕ, φ (k * p ^ 2 + r) = φ (k * p + r))
    (hj : (Nat.digits p j).sum < p) :
    ∃ i, i ≤ j ∧ i < p ^ 2 ∧ (Nat.digits p j).sum = (Nat.digits p i).sum ∧ φ j = φ i := by
  obtain ⟨B, A, hle, hA, hσ, heq⟩ := compress hp j
  have hB : B < p := by omega
  refine ⟨B * p + A, hle, ?_, hσ.trans (sum_two hp hB hA).symm, heq φ hφ⟩
  calc
    B * p + A < B * p + p := Nat.add_lt_add_left hA _
    _ = (B + 1) * p := (Nat.succ_mul B p).symm
    _ ≤ p * p := Nat.mul_le_mul_right _ hB
    _ = p ^ 2 := (sq p).symm

end Expo.SplitDigits
