module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-! # Digit sums below a power and near its upper endpoint -/

namespace Expo.Envelope

/-- Below `p ^ b`, there are at most `b` digits, each at most `p - 1`. -/
theorem digits_le {p j b : ℕ} (hp : p.Prime) (hj : j < p ^ b) :
    (Nat.digits p j).sum ≤ (p - 1) * b := by
  induction b generalizing j with
  | zero =>
    rw [pow_zero] at hj
    simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)]
  | succ b ih =>
    by_cases h : j = 0
    · simp [h]
    have hdiv : j / p < p ^ b := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]
      exact hj
    rw [Nat.digits_eq_cons_digits_div hp.one_lt h, List.sum_cons, Nat.mul_succ, add_comm]
    exact Nat.add_le_add (ih hdiv) (Nat.le_sub_one_of_lt (Nat.mod_lt j hp.pos))

/-- In the final block of length `p ^ b` below `p ^ a`, all higher digits are `p - 1`. -/
theorem digits_near {p a b j : ℕ} (hp : p.Prime) (hba : b + 2 ≤ a)
    (hlo : p ^ a - p ^ b ≤ j) (hhi : j < p ^ a) :
    (p - 1) * (a - b) ≤ (Nat.digits p j).sum := by
  have hpow : p ^ (a - b) * p ^ b = p ^ a := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hlow : p ^ (a - b) - 1 ≤ j / p ^ b := by
    rw [Nat.le_div_iff_mul_le (pow_pos hp.pos _), Nat.sub_mul, one_mul, hpow]
    exact hlo
  have hhigh : j / p ^ b < p ^ (a - b) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), hpow]
    exact hhi
  have hquot : j / p ^ b = p ^ (a - b) - 1 := by omega
  have hfull (k : ℕ) : (Nat.digits p (p ^ k - 1)).sum = (p - 1) * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp' := hp.one_lt
      have hstep : p ^ (k + 1) - 1 = (p - 1) + p * (p ^ k - 1) := by
        rw [pow_succ', Nat.mul_sub, mul_one]
        have := Nat.le_mul_of_pos_right p (pow_pos hp.pos k)
        omega
      rw [hstep, Nat.digits_add p hp' _ _ (by omega) (Or.inl (by omega)),
        List.sum_cons, ih, Nat.mul_succ, add_comm]
  have hdrop (k : ℕ) : (Nat.digits p (j / p ^ k)).sum ≤ (Nat.digits p j).sum := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      refine le_trans ?_ ih
      by_cases h : j / p ^ k = 0
      · simp [h]
      rw [Nat.digits_eq_cons_digits_div hp.one_lt h, List.sum_cons]
      exact Nat.le_add_left _ _
  rw [← hfull, ← hquot]
  exact hdrop b

end Expo.Envelope
