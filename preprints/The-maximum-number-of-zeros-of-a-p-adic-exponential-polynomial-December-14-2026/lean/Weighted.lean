module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Factorization

@[expose] public section

/-!
# A digit-sum bound for the coefficients of annihilators

Writing `σ j` for the base-`p` digit sum, a polynomial `P` satisfies `good p π d P`
if its coefficient of degree `j`, multiplied by `π ^ d`, is divisible by `π ^ σ j`.
The product rule adds the two values of `d`. Taking a prime power preserves
`d = 1` if `π ^ (p - 1)` divides `p`. No cancellation in the coefficient ring
is required.
-/

namespace Expo.Weighted

open Polynomial

variable {R : Type*} [CommRing R] {p d e : ℕ} {π : R} {P Q : R[X]}

/-- The coefficient bound in divisibility form. -/
def good (p : ℕ) (π : R) (d : ℕ) (P : R[X]) : Prop :=
  ∀ j : ℕ, π ^ (Nat.digits p j).sum ∣ π ^ d * P.coeff j

/-- Legendre's formula applied to `i! j! ∣ (i+j)!` gives digit subadditivity. -/
theorem digit_sum_add_le (hp : p.Prime) (i j : ℕ) :
    (Nat.digits p (i + j)).sum ≤ (Nat.digits p i).sum + (Nat.digits p j).sum := by
  have h := (Nat.factorization_le_iff_dvd
    (mul_ne_zero i.factorial_ne_zero j.factorial_ne_zero) (i+j).factorial_ne_zero).mpr
    (Nat.factorial_mul_factorial_dvd_factorial_add i j)
  rw [Nat.factorization_mul i.factorial_ne_zero j.factorial_ne_zero] at h
  have h' := Nat.mul_le_mul_left (p - 1) (h p)
  rw [Finsupp.add_apply, Nat.mul_add, Nat.sub_one_mul_factorization_factorial hp,
    Nat.sub_one_mul_factorization_factorial hp, Nat.sub_one_mul_factorization_factorial hp] at h'
  have := Nat.digit_sum_le p (i + j)
  omega

theorem digit_sum_mul_base (hp : p.Prime) (j : ℕ) :
    (Nat.digits p (j * p)).sum = (Nat.digits p j).sum := by
  by_cases hj : j = 0
  · simp [hj]
  rw [Nat.mul_comm, Nat.digits_base_mul hp.one_lt (Nat.pos_of_ne_zero hj),
    List.sum_cons, Nat.zero_add]

theorem good_zero : good p π d 0 := by
  intro j
  simp

theorem good_one (p : ℕ) (π : R) : good p π 0 1 := by
  intro j
  by_cases hj : j = 0 <;> simp [coeff_one, hj]

theorem good_C (p : ℕ) (π : R) (d : ℕ) (a : R) : good p π d (C a) := by
  intro j
  by_cases hj : j = 0 <;> simp [coeff_C, hj]

theorem good_monomial {j : ℕ} {a : R} (ha : π ^ (Nat.digits p j).sum ∣ π ^ d * a) :
    good p π d (monomial j a) := by
  intro k
  by_cases hj : j = k
  · subst k
    rwa [coeff_monomial_same]
  simp [coeff_monomial, hj]

theorem good_add (hP : good p π d P) (hQ : good p π d Q) : good p π d (P + Q) := by
  intro j
  rw [coeff_add, mul_add]
  exact dvd_add (hP j) (hQ j)

theorem good_sub (hP : good p π d P) (hQ : good p π d Q) : good p π d (P - Q) := by
  intro j
  rw [coeff_sub, mul_sub]
  exact dvd_sub (hP j) (hQ j)

theorem good_linear (hp : p.Prime) (π a : R) : good p π 1 (X - C a) := by
  refine good_sub ?_ (good_C p π 1 a)
  change good p π 1 (monomial 1 (1 : R))
  apply good_monomial
  simp [Nat.digits_of_lt p 1 Nat.one_ne_zero hp.one_lt]

/-- Each summand of the convolution satisfies the bound separately. -/
theorem good_mul (hp : p.Prime) (hP : good p π d P) (hQ : good p π e Q) :
    good p π (d + e) (P * Q) := by
  intro j
  rw [coeff_mul, Finset.mul_sum]
  apply Finset.dvd_sum
  rintro ⟨i, k⟩ hik
  have heq : i + k = j := Finset.mem_antidiagonal.mp hik
  subst j
  refine (pow_dvd_pow π (digit_sum_add_le hp i k)).trans ?_
  rw [pow_add, pow_add, mul_mul_mul_comm]
  exact mul_dvd_mul (hP i) (hQ k)

theorem good_pow (hp : p.Prime) (hP : good p π 1 P) (k : ℕ) : good p π k (P ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact good_one p π
  | succ k ih => rw [pow_succ]; exact good_mul hp ih hP

/-- A scalar divisible by `π ^ e` allows the exponent on the right to drop by `e`. -/
theorem good_mul_C_of_dvd {a : R} (hP : good p π (d + e) P) (ha : π ^ e ∣ a) :
    good p π d (P * C a) := by
  intro j
  obtain ⟨b, rfl⟩ := ha
  rw [coeff_mul_C]
  simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using
    dvd_mul_of_dvd_left (hP j) b

/-- The two outer binomial terms use the power hypotheses. The mixed terms
gain `p - 1` powers of `π` from the binomial coefficient. -/
theorem good_add_pow_prime (hp : p.Prime) (hdiv : π ^ (p - 1) ∣ (p : R))
    (hP : good p π 1 P) (hQ : good p π 1 Q)
    (hPp : good p π 1 (P ^ p)) (hQp : good p π 1 (Q ^ p)) :
    good p π 1 ((P + Q) ^ p) := by
  rw [add_pow]
  refine Finset.sum_induction _ (good p π 1) (fun _ _ => good_add) good_zero ?_
  intro k hk
  by_cases h0 : k = 0
  · simpa [h0] using hQp
  by_cases heq : k = p
  · simpa [heq] using hPp
  have hlt : k < p := by have := Finset.mem_range.mp hk; omega
  rw [← C_eq_natCast]
  refine good_mul_C_of_dvd (e := p - 1) ?_
    (hdiv.trans (Nat.cast_dvd_cast (hp.dvd_choose_self h0 hlt)))
  have h := good_mul hp (good_pow hp hP k) (good_pow hp hQ (p - k))
  rwa [show k + (p - k) = 1 + (p - 1) by omega] at h

/-- The power bound for an individual monomial uses `σ (j * p) = σ j`. -/
theorem good_monomial_pow_prime (hp : p.Prime) {j : ℕ} {a : R}
    (ha : π ^ (Nat.digits p j).sum ∣ π ^ 1 * a) :
    good p π 1 (monomial j a ^ p) := by
  rw [monomial_pow]
  apply good_monomial
  rw [digit_sum_mul_base hp]
  exact ha.trans (mul_dvd_mul_left _ (dvd_pow_self a hp.ne_zero))

/-- Summing the monomials preserves the simultaneous bounds for a polynomial
and its `p`th power. -/
theorem good_pow_prime (hp : p.Prime) (hdiv : π ^ (p - 1) ∣ (p : R))
    (hP : good p π 1 P) : good p π 1 (P ^ p) := by
  suffices good p π 1 P ∧ good p π 1 (P ^ p) from this.2
  rw [← P.sum_monomial_eq, sum_def]
  refine Finset.sum_induction _ (fun Q => good p π 1 Q ∧ good p π 1 (Q ^ p)) ?_ ?_ ?_
  · rintro A B ⟨hA, hAp⟩ ⟨hB, hBp⟩
    exact ⟨good_add hA hB, good_add_pow_prime hp hdiv hA hB hAp hBp⟩
  · rw [zero_pow hp.ne_zero]
    exact ⟨good_zero, good_zero⟩
  · intro j _
    exact ⟨good_monomial (hP j), good_monomial_pow_prime hp (hP j)⟩

/-- The update adjoining a linear factor keeps the coefficient bound. -/
theorem good_step (hp : p.Prime) (hdiv : π ^ (p - 1) ∣ (p : R))
    (hP : good p π 1 P) (b : R) : good p π 1 (P ^ p - C b * P) := by
  refine good_sub (good_pow_prime hp hdiv hP) ?_
  simpa only [Nat.zero_add] using good_mul hp (good_C p π 0 b) hP

end Expo.Weighted
