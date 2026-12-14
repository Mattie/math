module

public import Boundary
public import Convergence

@[expose] public section

namespace Multiplicity
open PowerSeries

variable {K : Type*} [NormedField K] {r : ℝ} {a b : K} {i j k : ℕ}

theorem last_pow_C (hr : 0 < r) (ha : a ≠ 0) (i : ℕ) :
    Last (X^i * C a) r i := by
  have he : weight (X^i * C a) r i = ‖a‖ * r^i := by simp [weight, coeff_mul_C]
  have hp := mul_pos (norm_pos_iff.mpr ha) (pow_pos hr i)
  refine ⟨he.symm ▸ hp, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j; exact le_rfl
    rw [he]
    simpa [weight, coeff_mul_C, coeff_X_pow, h] using hp.le
  · intro j h
    rw [he]
    simpa [weight, coeff_mul_C, coeff_X_pow, h.ne'] using hp

theorem last_pow (K : Type*) [NormedField K] (i : ℕ) : Last ((X : PowerSeries K)^i) 1 i := by
  simpa using last_pow_C zero_lt_one (one_ne_zero (α := K)) i

theorem last_two (hr : 0 < r) (hij : i < j) (hab : ‖b‖ * r^j < ‖a‖ * r^i) :
    Last (X^i * C a + X^j * C b) r i := by
  have hpos := lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) hab
  have he : weight (X^i * C a + X^j * C b) r i = ‖a‖ * r^i := by
    simp [weight, coeff_mul_C, coeff_X_pow, hij.ne]
  have h (k : ℕ) (hk : k ≠ i) : weight (X^i * C a + X^j * C b) r k < ‖a‖ * r^i := by
    by_cases hkj : k = j
    · subst k; simpa [weight, coeff_mul_C, coeff_X_pow, hk] using hab
    simpa [weight, coeff_mul_C, coeff_X_pow, hk, hkj] using hpos
  constructor
  · rwa [he]
  · intro k
    by_cases hi : k = i
    · subst k; exact le_rfl
    rw [he]
    exact (h k hi).le
  · intro k hki
    rw [he]
    exact h k hki.ne'

theorem Last.unshift {f : PowerSeries K} (hr : 0 < r) (h : Last (X^k * f) r (i+k)) :
    Last f r i := by
  have he (j : ℕ) : weight (X^k * f) r (j+k) = weight f r j * r^k := by
    rw [weight, coeff_X_pow_mul, pow_add, weight, mul_assoc]
  have hp := pow_pos hr k
  constructor
  · have h0 := h.pos
    rw [he] at h0
    exact pos_of_mul_pos_left h0 hp.le
  · intro j
    have hl := h.le (j+k)
    rw [he, he] at hl
    exact le_of_mul_le_mul_right hl hp
  · intro j hj
    have hl := h.strict (j+k) (Nat.add_lt_add_right hj k)
    rw [he, he] at hl
    exact lt_of_mul_lt_mul_right hl hp.le

theorem conv_pow (K : Type*) [NormedField K] (hr : 0 < r) (i : ℕ) :
    ConvergesOn ((X : PowerSeries K)^i) r := by
  simpa using converges_poly hr ((Polynomial.X : Polynomial K)^i)

end Multiplicity
