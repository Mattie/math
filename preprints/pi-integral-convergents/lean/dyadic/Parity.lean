module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

noncomputable section
open Finset
open scoped Nat
/-!
The power of 2 for every pair A, b with b positive and A ≡ b (mod 2).
This file is self-contained. It shares elementary valuation and monomial integral arguments
with the narrower Dyadic.lean and requires no compiled local modules.
-/
namespace PiDyadicParity

/-- A lower bound on the dyadic valuation, admitting a zero term as well. -/
def AtLeast (t : ℤ) (x : ℚ) : Prop := x ≠ 0 → t ≤ padicValRat 2 x

private theorem zero_bound (t : ℤ) : AtLeast t 0 := fun h => (h rfl).elim

private theorem AtLeast.weaken {x : ℚ} {u v : ℤ} (hx : AtLeast u x) (h : v ≤ u) :
    AtLeast v x := fun hn => h.trans (hx hn)

private theorem AtLeast.add {x y : ℚ} {u : ℤ} (hx : AtLeast u x) (hy : AtLeast u y) :
    AtLeast u (x+y) := by
  by_cases h : x = 0
  · simpa only [h, zero_add] using hy
  by_cases k : y = 0
  · simpa only [k, add_zero] using hx
  intro hn
  exact (le_min (hx h) (hy k)).trans (padicValRat.min_le_padicValRat_add hn)

private theorem AtLeast.neg {x : ℚ} {u : ℤ} (hx : AtLeast u x) : AtLeast u (-x) := by
  intro hn
  rw [padicValRat.neg]
  exact hx (neg_ne_zero.mp hn)

private theorem AtLeast.sub {x y : ℚ} {u : ℤ} (hx : AtLeast u x) (hy : AtLeast u y) :
    AtLeast u (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

private theorem AtLeast.mul {x y : ℚ} {u v : ℤ} (hx : AtLeast u x) (hy : AtLeast v y) :
    AtLeast (u+v) (x*y) := by
  intro hn
  obtain ⟨h,k⟩ := mul_ne_zero_iff.mp hn
  rw [padicValRat.mul h k]
  exact add_le_add (hx h) (hy k)

private theorem bound_sum {u : ℤ} (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ j ∈ s, AtLeast u (f j)) : AtLeast u (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_bound u
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun i hi => h i (by simp [hi])))

private theorem dominant {x y : ℚ} (hx : x ≠ 0) (hy : AtLeast (padicValRat 2 x+1) y) :
    x+y ≠ 0 ∧ padicValRat 2 (x+y) = padicValRat 2 x := by
  by_cases h : y = 0
  · simp [h,hx]
  have hv := hy h
  have hn : x+y ≠ 0 := by
    intro he
    have hyx : y = -x := by rw [eq_neg_iff_add_eq_zero, add_comm, he]
    rw [hyx, padicValRat.neg] at hv
    omega
  exact ⟨hn, padicValRat.add_eq_of_lt hn hx h (by omega)⟩

private theorem bound_nat (a : ℕ) : AtLeast 0 (a : ℚ) := fun _ => by simp

private theorem val_two : padicValRat 2 2 = 1 := by
  simpa using (padicValRat.self (p := 2) (by decide))

private theorem val_four : padicValRat 2 4 = 2 := by
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, val_two]
  norm_num

private theorem val_odd (a : ℕ) : padicValRat 2 (↑(2*a+1) : ℚ) = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (by omega)]
  rfl

private theorem bound_div_odd {x : ℚ} {u : ℤ} (hx : AtLeast u x) (a : ℕ) :
    AtLeast u (x / (↑(2*a+1) : ℚ)) := by
  have hd : (↑(2*a+1) : ℚ) ≠ 0 := by positivity
  intro hn
  have h : x ≠ 0 := (div_ne_zero_iff.mp hn).1
  rw [padicValRat.div h hd, val_odd, sub_zero]
  exact hx h

private theorem bound_two_pow (k : ℕ) : AtLeast (k : ℤ) ((2 : ℚ)^k) := by
  intro _
  rw [padicValRat.pow, val_two, mul_one]

private theorem bound_one : AtLeast 0 1 := fun _ => by simp

private theorem bound_two : AtLeast 1 2 := fun _ => val_two.ge

/-- The rational evaluation of the integral of x^(d*a) (1+x^d)^b on [0,1]. -/
def moment (d a b : ℕ) : ℚ :=
  ∑ i ∈ range (b+1), (b.choose i : ℚ) * (1 / (↑(d*(a+i)+1) : ℚ))

private theorem moment_zero (d a : ℕ) : moment d a 0 = 1 / (↑(d*a+1) : ℚ) := by
  simp [moment]

private theorem moment_succ (d a b : ℕ) :
    moment d a (b+1) = moment d a b + moment d (a+1) b := by
  unfold moment
  have h := Finset.sum_choose_succ_mul (fun i _ => 1 / (↑(d*(a+i)+1) : ℚ)) b
  refine h.trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show a+(i+1) = a+1+i by omega]

private theorem moment_even_relation (a b : ℕ) :
    (2*(a : ℚ) + 2*(b+1) + 1) * moment 2 a (b+1) =
      2^(b+1) + 2*(b+1)*moment 2 a b := by
  induction b generalizing a with
  | zero =>
    rw [moment_succ, moment_zero, moment_zero]
    push_cast
    field_simp
    ring
  | succ b ih =>
    rw [moment_succ 2 a (b+1)]
    push_cast
    have h := ih (a+1)
    push_cast at h
    linear_combination ih a + h - (2*(b+1) : ℚ) * (moment_succ 2 a b)

private theorem moment_even_bound (a b : ℕ) : AtLeast b (moment 2 a b) := by
  induction b with
  | zero =>
    rw [moment_zero]
    exact bound_div_odd bound_one a
  | succ b ih =>
    have hv : padicValRat 2 (2*(a : ℚ)+2*(b+1)+1) = 0 := by
      convert val_odd (a+(b+1)) using 2
      push_cast
      ring
    have ht := (bound_two.mul (bound_nat (b+1))).mul ih
    have h : AtLeast (↑(b+1) : ℤ) (2*(↑b+1)*moment 2 a b) := by
      push_cast at ht ⊢
      exact ht.weaken (by omega)
    have hh := (bound_two_pow (b+1)).add h
    rw [← moment_even_relation] at hh
    intro hn
    have hd : 2*(a : ℚ)+2*(b+1)+1 ≠ 0 := by positivity
    have hs := hh (mul_ne_zero hd hn)
    rwa [padicValRat.mul hd hn, hv, zero_add] at hs

private theorem moment_even_one (a : ℕ) : AtLeast 2 (moment 2 a 1) := by
  have he : moment 2 a 1 =
      (4 : ℚ) * ↑(a+1) / (↑(2*a+1) : ℚ) / (↑(2*(a+1)+1) : ℚ) := by
    rw [moment_succ, moment_zero, moment_zero]
    push_cast
    field_simp
    ring
  rw [he]
  have h4 : AtLeast 2 4 := fun _ => val_four.ge
  exact bound_div_odd (bound_div_odd ((h4.mul (bound_nat (a+1))).weaken (by omega)) a) (a+1)

/-- Beta(a+1,b+1), written with factorials for the exact valuation calculation. -/
def beta (a b : ℕ) : ℚ :=
  (↑(a !) : ℚ) * ↑(b !) / ↑((a+b+1)!)

private theorem beta_nonzero (a b : ℕ) : beta a b ≠ 0 := by
  unfold beta
  exact div_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero a)
    (by exact_mod_cast Nat.factorial_ne_zero b)) (by exact_mod_cast Nat.factorial_ne_zero _)

private theorem val_beta (a b : ℕ) :
    padicValRat 2 (beta a b) =
      (multiplicity 2 (a !) : ℤ) + multiplicity 2 (b !) - multiplicity 2 ((a+b+1)!) := by
  have ha : (↑(a !) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : (↑(b !) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  have hc : (↑((a+b+1)!) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [beta, padicValRat.div (mul_ne_zero ha hb) hc, padicValRat.mul ha hb]
  simp

private theorem beta_zero (a : ℕ) : beta a 0 = 1 / (↑(a+1) : ℚ) := by
  have ha : (↑(a !) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  rw [beta, add_zero, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_one, Nat.cast_mul]
  field_simp

private theorem beta_succ (a b : ℕ) :
    beta a (b+1) = beta a b - beta (a+1) b := by
  have hc : (↑((a+b+1)!) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  unfold beta
  rw [show a+(b+1) = a+b+1 by omega, show a+1+b = a+b+1 by omega,
    Nat.factorial_succ (a+b+1), Nat.factorial_succ a, Nat.factorial_succ b]
  push_cast
  field_simp
  ring

/-- A rational form of the valuation bound on the integral from -1 to 1. -/
theorem symmetric_bound (a b : ℕ) :
    AtLeast 1 (moment 1 a b + (-1 : ℚ)^a * beta a b) := by
  induction b generalizing a with
  | zero =>
    rw [moment_zero, one_mul, beta_zero]
    rcases Nat.even_or_odd a with ⟨r, hr⟩ | hr
    · have he : Even a := ⟨r, hr⟩
      rw [he.neg_one_pow, one_mul, show a = 2*r by omega, ← add_div, one_add_one_eq_two]
      exact bound_div_odd bound_two r
    · rw [hr.neg_one_pow, neg_one_mul, add_neg_cancel]
      exact zero_bound 1
  | succ b ih =>
    rw [moment_succ, beta_succ]
    have h := (ih a).add (ih (a+1))
    rw [pow_succ] at h
    convert h using 1
    ring

private theorem factorial_bound {a b : ℕ} (h : a ≤ b) :
    multiplicity 2 (a !) ≤ multiplicity 2 (b !) :=
  (multiplicity_dvd_iff_le (Nat.factorial_ne_zero b)).mp
    ((pow_multiplicity_dvd 2 (a !)).trans (Nat.factorial_dvd_factorial h))

private theorem choose_val {a b : ℕ} (h : b ≤ a) :
    multiplicity 2 (a.choose b) + multiplicity 2 (b !) + multiplicity 2 ((a-b)!) =
      multiplicity 2 (a !) := by
  rw [← Nat.multiplicity_mul (Nat.choose_ne_zero h) (Nat.factorial_ne_zero _),
    ← Nat.multiplicity_mul (mul_ne_zero (Nat.choose_ne_zero h)
      (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _), Nat.choose_mul_factorial_mul_factorial h]

private theorem val_factorial_odd (j : ℕ) :
    multiplicity 2 ((2*j+1)!) = multiplicity 2 ((2*j)!) :=
  multiplicity_factorial_mul_add j (by decide : 1 < 2)

private theorem odd_choose_bound {b k : ℕ} (hk : k < b) (ho : k%2 = 1) :
    multiplicity 2 b ≤ multiplicity 2 (b.choose k) := by
  have e := Nat.add_one_mul_choose_eq (b-1) (k-1)
  rw [show b-1+1 = b by omega, show k-1+1 = k by omega] at e
  have h := congrArg (multiplicity 2) e
  rw [Nat.multiplicity_mul (by omega) (Nat.choose_ne_zero (by omega)),
    Nat.multiplicity_mul (Nat.choose_ne_zero (by omega)) (by omega),
    multiplicity_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ k)] at h
  omega

/-- The integral of the polynomial (x^(2d) - (-1)^d)/(1+x²). -/
def tail : ℕ → ℚ
  | 0 => 0
  | d+1 => 1 / (↑(2*d+1) : ℚ) - tail d

private theorem tail_bound (d : ℕ) : AtLeast 0 (tail d) := by
  induction d with
  | zero => exact zero_bound 0
  | succ d ih => exact (bound_div_odd bound_one d).sub ih

open Polynomial

/-- The integral functional defined by the rational monomial rule x^k ↦ 1/(k+1). -/
def coeffIntegral : ℤ[X] →ₗ[ℤ] ℚ :=
  Polynomial.lsum (fun i => LinearMap.toSpanSingleton ℤ ℚ (1 / ((i : ℚ)+1)))

theorem coeffIntegral_sum (S : ℤ[X]) {L : ℕ} (h : S.natDegree < L) :
    coeffIntegral S = ∑ k ∈ range L, (S.coeff k : ℚ) / ((k : ℚ)+1) := by
  rw [coeffIntegral, Polynomial.lsum_apply,
    Polynomial.sum_over_range' S (fun _ => map_zero _) L h]
  apply Finset.sum_congr rfl
  intro k _
  rw [LinearMap.toSpanSingleton_apply, zsmul_eq_mul, ← mul_div_assoc, mul_one]

private theorem coeffIntegral_monomial (k : ℕ) :
    coeffIntegral (X^k) = 1 / (↑(k+1) : ℚ) := by
  rw [coeffIntegral, Polynomial.lsum_apply, Polynomial.X_pow_eq_monomial,
    Polynomial.sum_monomial_index _ _ (by simp), LinearMap.toSpanSingleton_apply,
    one_smul, Nat.cast_add, Nat.cast_one]

private theorem coeffIntegral_scale (c : ℤ) (S : ℤ[X]) :
    coeffIntegral (C c * S) = (c : ℚ) * coeffIntegral S := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, zsmul_eq_mul]

private theorem coeffIntegral_even (a b : ℕ) :
    coeffIntegral (X^(2*a) * (1+X^2)^b) = moment 2 a b := by
  induction b generalizing a with
  | zero => rw [pow_zero, mul_one, coeffIntegral_monomial, moment_zero]
  | succ b ih =>
    have h : (X : ℤ[X])^(2*a) * (1+X^2)^(b+1) =
        X^(2*a) * (1+X^2)^b + X^(2*(a+1)) * (1+X^2)^b := by
      rw [pow_succ, show 2*(a+1) = 2*a+2 by omega, pow_add]
      ring
    rw [h, map_add, ih, ih, moment_succ]

private theorem coeffIntegral_odd (a b : ℕ) :
    coeffIntegral (X^(2*a+1) * (1+X^2)^b) = moment 1 a b / 2 := by
  induction b generalizing a with
  | zero =>
    rw [pow_zero, mul_one, coeffIntegral_monomial, moment_zero]
    push_cast
    field_simp
    ring
  | succ b ih =>
    have h : (X : ℤ[X])^(2*a+1) * (1+X^2)^(b+1) =
        X^(2*a+1) * (1+X^2)^b + X^(2*(a+1)+1) * (1+X^2)^b := by
      rw [pow_succ _ b, show 2*(a+1)+1 = 2*a+1+2 by omega, pow_add X (2*a+1)]
      ring
    rw [h, map_add, ih, ih, moment_succ, add_div]

/-- Division of the last monomial by 1+X². -/
def tailPoly : ℕ → ℤ[X]
  | 0 => 0
  | d+1 => X^(2*d) - tailPoly d

private theorem tailPoly_integral (d : ℕ) : coeffIntegral (tailPoly d) = tail d := by
  induction d with
  | zero => rw [tailPoly, map_zero, tail]
  | succ d ih => rw [tailPoly, map_sub, coeffIntegral_monomial, ih, tail]

private theorem tailPoly_identity (d : ℕ) :
    (1+X^2) * tailPoly d = X^(2*d) - C ((-1 : ℤ)^d) := by
  induction d with
  | zero => simp [tailPoly]
  | succ d ih =>
    rw [tailPoly, mul_sub, ih, pow_succ (-1 : ℤ), map_mul, map_neg, map_one,
      show 2*(d+1) = 2*d+2 by omega, pow_add X (2*d)]
    ring

/-- The remainder evaluating X^A (1-X)^(2b) at i for A ≡ b (mod 2). -/
def residue (A b : ℕ) : ℤ := (-2 : ℤ)^b * (-1)^((A+b)/2)

/-- The k-th term after extracting 1+X² in the binomial expansion. -/
def quotientTerm (A b k : ℕ) : ℤ[X] :=
  C (((-2 : ℤ)^k) * (b.choose k : ℤ)) * (X^(A+k) * (1+X^2)^(b-1-k))

def quotient (A b : ℕ) : ℤ[X] :=
  (∑ k ∈ range b, quotientTerm A b k) + C ((-2 : ℤ)^b) * tailPoly ((A+b)/2)

private theorem quotientTerm_mul (A b k : ℕ) (hk : k < b) :
    (1+X^2) * quotientTerm A b k =
      X^A * ((-2*X)^k * (1+X^2)^(b-k) * (↑(b.choose k) : ℤ[X])) := by
  rw [quotientTerm, map_mul, map_pow, map_neg, map_ofNat, Polynomial.C_eq_natCast,
    show b-k = (b-1-k)+1 by omega, pow_succ (1+X^2 : ℤ[X]),
    mul_pow (-2 : ℤ[X]), pow_add X A]
  ring

private theorem last_term_identity {A b : ℕ} (hp : A%2 = b%2) :
    X^A * (-2*X : ℤ[X])^b =
      (1+X^2) * (C ((-2 : ℤ)^b) * tailPoly ((A+b)/2)) + C (residue A b) := by
  rw [mul_left_comm (1+X^2 : ℤ[X]), tailPoly_identity,
    show 2*((A+b)/2) = A+b by omega, pow_add X A, mul_pow (-2 : ℤ[X]),
    residue, map_mul, map_pow, map_neg, map_ofNat]
  ring

/-- Existence of the required integer quotient. -/
theorem quotient_identity {A b : ℕ} (hp : A%2 = b%2) :
    (X : ℤ[X])^A * (1-X)^(2*b) = (1+X^2) * quotient A b + C (residue A b) := by
  have h : ((1-X) : ℤ[X])^(2*b) = (-2*X + (1+X^2))^b := by
    rw [pow_mul]
    exact congrArg (fun t : ℤ[X] => t^b) (by ring)
  rw [h, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, mul_one, mul_add, last_term_identity hp, quotient,
    mul_add (1+X^2 : ℤ[X]), add_assoc, Finset.mul_sum, Finset.mul_sum]
  apply congrArg (· + _)
  apply Finset.sum_congr rfl
  intro k hk
  exact (quotientTerm_mul A b k (mem_range.mp hk)).symm
private theorem D_degree : (1 + (X : ℤ[X])^2).natDegree = 2 := by
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt,
    Polynomial.natDegree_X_pow]
  simp

private theorem D_nonzero : (1 + (X : ℤ[X])^2) ≠ 0 := by
  intro h
  have he := D_degree
  rw [h, Polynomial.natDegree_zero] at he
  omega

theorem polynomial_degree (A : ℕ) {b : ℕ} (hb : 0 < b) (S : ℤ[X])
    (hS : X^(A) * (1-X)^(2*b) = (1+X^2)*S + C (residue A b)) :
    S.natDegree < A+2*b := by
  by_cases hs : S = 0
  · rw [hs, Polynomial.natDegree_zero]
    omega
  have h₁ : ((1-X) : ℤ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have h₂ : ((1-X : ℤ[X])^(2*b)).natDegree ≤ 2*b :=
    (Polynomial.natDegree_pow_le_of_le (2*b) h₁).trans (by simp)
  have h₃ : (X^(A)*(1-X : ℤ[X])^(2*b)).natDegree ≤ A+2*b :=
    Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_pow _).le h₂
  have h₄ := Polynomial.natDegree_sub_le_of_le h₃
    (Polynomial.natDegree_C (residue A b)).le
  rw [hS, add_sub_cancel_right, Polynomial.natDegree_mul D_nonzero hs, D_degree] at h₄
  omega

/-- The first binomial index k at which A+k is odd. -/
def first (b : ℕ) : ℕ := 1 - b%2

def gap (b : ℕ) : ℕ := b - first b

/-- For A ≡ b (mod 2), the exponent a in the first reflected beta term is A/2. -/
def leadVal (A b : ℕ) : ℤ :=
  (first b : ℤ) - 1 + multiplicity 2 (b.choose (first b)) -
    multiplicity 2 (A/2 + gap b) - multiplicity 2 ((A/2 + gap b - 1).choose (A/2))

private theorem first_lt {b : ℕ} (hb : 0 < b) : first b < b := by
  unfold first
  omega

private theorem gap_pos {b : ℕ} (hb : 0 < b) : 0 < gap b := by
  unfold gap
  have := first_lt hb
  omega

private theorem gap_odd {b : ℕ} (hb : 0 < b) : gap b % 2 = 1 := by
  unfold gap first
  omega

private theorem first_cases (b : ℕ) : first b = 0 ∨ first b = 1 := by
  unfold first
  omega

private theorem odd_fact {k : ℕ} (ho : k%2 = 1) :
    multiplicity 2 (k !) = multiplicity 2 ((k-1)!) := by
  have he : k = 2*(k/2)+1 := by omega
  have h := val_factorial_odd (k/2)
  rwa [← he, show 2*(k/2) = k-1 by omega] at h

private theorem leading_factorials (A : ℕ) {b : ℕ} (hb : 0 < b) :
    leadVal A b = (first b : ℤ) - 1 + multiplicity 2 (b !) +
      multiplicity 2 ((A/2)!) - multiplicity 2 ((A/2 + gap b)!) := by
  have hd := gap_pos hb
  have h₀ := choose_val (first_lt hb).le
  have he : multiplicity 2 ((first b)!) = 0 := by
    rcases first_cases b with h | h <;> simp [h]
  rw [he, show b - first b = gap b by rfl, odd_fact (gap_odd hb)] at h₀
  have h₁ := choose_val (a := A/2 + gap b - 1) (b := A/2) (by omega)
  rw [show A/2 + gap b - 1 - A/2 = gap b - 1 by omega] at h₁
  have h₂ := congrArg (multiplicity 2) (Nat.factorial_succ (A/2 + gap b - 1))
  rw [show A/2 + gap b - 1 + 1 = A/2 + gap b by omega,
    Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero _)] at h₂
  unfold leadVal
  omega

private theorem lead_le (A b : ℕ) : leadVal A b ≤ (multiplicity 2 b : ℤ) := by
  unfold leadVal
  rcases first_cases b with h | h
  · rw [h, Nat.choose_zero_right, multiplicity_one_right]
    omega
  · rw [h, Nat.choose_one_right]
    omega

private theorem lead_lt (A : ℕ) {b : ℕ} (hb : 0 < b) : leadVal A b < b := by
  have h := (multiplicity_le_nat_log (p := 2) b).trans_lt (Nat.log_lt_self 2 hb.ne')
  have := lead_le A b
  omega

private theorem lead_odd_le {A b k : ℕ} (hp : A%2 = b%2) (hk : k < b) (ho : (A+k)%2 = 1) :
    leadVal A b + 1 ≤ (k : ℤ) + multiplicity 2 (b.choose k) := by
  by_cases he : first b = 0
  · unfold leadVal
    rw [he, Nat.choose_zero_right, multiplicity_one_right]
    omega
  · have h : k%2 = 1 := by unfold first at he; omega
    have h₁ := odd_choose_bound hk h
    have h₂ := lead_le A b
    omega

private theorem first_odd {A b : ℕ} (hp : A%2 = b%2) :
    (A + first b)%2 = 1 := by
  unfold first
  omega

/-- The binomial multiplier after the change of variable t = x². -/
def weight (b k : ℕ) : ℚ := (-2 : ℚ)^k * (b.choose k : ℚ) / 2

private theorem weight_nonzero {b k : ℕ} (hk : k < b) : weight b k ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hk.le))) (by norm_num)

private theorem weight_val {b k : ℕ} (hk : k < b) :
    padicValRat 2 (weight b k) = (k : ℤ) - 1 + multiplicity 2 (b.choose k) := by
  have h : (-2 : ℚ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hc : (b.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hk.le)
  rw [weight, padicValRat.div (mul_ne_zero h hc) (by norm_num),
    padicValRat.mul h hc, padicValRat.pow, padicValRat.neg, val_two, padicValRat.of_nat]
  omega

/-- The beta contribution for an index k with A+k odd. -/
def mainTerm (A b k : ℕ) : ℚ :=
  -(weight b k * ((-1 : ℚ)^((A+k)/2) * beta ((A+k)/2) (b-1-k)))

private theorem main_nonzero (A : ℕ) {b k : ℕ} (hk : k < b) :
    mainTerm A b k ≠ 0 := by
  unfold mainTerm
  exact neg_ne_zero.mpr (mul_ne_zero (weight_nonzero hk)
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (beta_nonzero _ _)))

private theorem main_value {A b k : ℕ} (hp : A%2 = b%2) (hk : k < b) (ho : (A+k)%2 = 1) :
    padicValRat 2 (mainTerm A b k) =
      (k : ℤ) - 1 + multiplicity 2 (b !) - multiplicity 2 (k !) +
        multiplicity 2 (((A+k)/2)!) - multiplicity 2 (((A+k)/2 + (b-k))!) := by
  have hc := choose_val hk.le
  rw [odd_fact (show (b-k)%2 = 1 by omega), show b-k-1 = b-1-k by omega] at hc
  have hs : (-1 : ℚ)^((A+k)/2) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mainTerm, padicValRat.neg, padicValRat.mul (weight_nonzero hk)
    (mul_ne_zero hs (beta_nonzero _ _)), weight_val hk,
    padicValRat.mul hs (beta_nonzero _ _), padicValRat.pow, padicValRat.neg,
    padicValRat.one, val_beta,
    show (A+k)/2 + (b-1-k)+1 = (A+k)/2 + (b-k) by omega]
  omega

private theorem main_first {A b : ℕ} (hp : A%2 = b%2) (hb : 0 < b) :
    padicValRat 2 (mainTerm A b (first b)) = leadVal A b := by
  have h : (A+first b)/2 = A/2 := by unfold first; omega
  have hf : multiplicity 2 ((first b)!) = 0 := by
    rcases first_cases b with h | h <;> simp [h]
  rw [main_value hp (first_lt hb) (first_odd hp), leading_factorials A hb, h, hf, gap]
  omega

private theorem later_terms {A b k : ℕ} (hp : A%2 = b%2) (hk : k < b)
    (ho : (A+k)%2 = 1) (hne : k ≠ first b) :
    leadVal A b < padicValRat 2 (mainTerm A b k) := by
  have hb : 0 < b := by omega
  rw [main_value hp hk ho, leading_factorials A hb]
  have h₀ : first b < k := by unfold first at *; omega
  have h₁ := factorial_bound (show A/2 ≤ (A+k)/2 by omega)
  have h₂ := factorial_bound (show (A+k)/2 + (b-k) ≤ A/2 + gap b by
    unfold gap first
    unfold first at h₀
    omega)
  have ht : multiplicity 2 (k !) < k - first b := by
    rcases first_cases b with hf | hf
    · rw [hf, Nat.sub_zero]
      exact multiplicity_factorial_lt_of_ne_zero 2 (by omega)
    · have hx : k%2 = 1 := by unfold first at hf; omega
      rw [hf, odd_fact hx]
      exact multiplicity_factorial_lt_of_ne_zero 2 (by omega)
  omega

private theorem odd_error {A b k : ℕ} (hp : A%2 = b%2) (hk : k < b) (ho : (A+k)%2 = 1) :
    AtLeast (leadVal A b + 1)
      (coeffIntegral (quotientTerm A b k) - mainTerm A b k) := by
  have he : coeffIntegral (quotientTerm A b k) - mainTerm A b k =
      weight b k * (moment 1 ((A+k)/2) (b-1-k) +
         (-1 : ℚ)^((A+k)/2) * beta ((A+k)/2) (b-1-k)) := by
    rw [quotientTerm, coeffIntegral_scale,
      show (X : ℤ[X])^(A+k) = X^(2*((A+k)/2)+1) by rw [show 2*((A+k)/2)+1 = A+k by omega],
      coeffIntegral_odd, mainTerm, weight]
    push_cast
    ring
  rw [he]
  have hw : AtLeast (leadVal A b) (weight b k) := by
    intro _
    rw [weight_val hk]
    have := lead_odd_le hp hk ho
    omega
  exact hw.mul (symmetric_bound _ _)

private theorem neg_two_bound (k : ℕ) : AtLeast k ((-2 : ℚ)^k) := by
  intro _
  rw [padicValRat.pow, padicValRat.neg, val_two, mul_one]

private theorem even_error {A b k : ℕ} (hp : A%2 = b%2) (hk : k < b) (he : (A+k)%2 = 0) :
    AtLeast (leadVal A b + 1) (coeffIntegral (quotientTerm A b k)) := by
  rw [quotientTerm, coeffIntegral_scale, show (X : ℤ[X])^(A+k) = X^(2*((A+k)/2)) by
    rw [show 2*((A+k)/2) = A+k by omega], coeffIntegral_even]
  push_cast
  have hw := (neg_two_bound k).mul (bound_nat (b.choose k))
  by_cases hb : 2 < b
  · have h := multiplicity_add_le_self hb
    have := lead_le A b
    exact (hw.mul (moment_even_bound _ _)).weaken (by omega)
  · have h : b = 2 ∧ k = 0 := by omega
    rw [show b-1-k = 1 by omega]
    have := lead_lt A (show 0 < b by omega)
    exact (hw.mul (moment_even_one _)).weaken (by omega)

private theorem other_error {A b k : ℕ} (hp : A%2 = b%2) (hk : k < b) (hne : k ≠ first b) :
    AtLeast (leadVal A b + 1) (coeffIntegral (quotientTerm A b k)) := by
  rcases Nat.mod_two_eq_zero_or_one (A+k) with he | ho
  · exact even_error hp hk he
  · have hm : AtLeast (leadVal A b + 1) (mainTerm A b k) := by
      intro _
      have := later_terms hp hk ho hne
      omega
    have h := (odd_error hp hk ho).add hm
    rwa [sub_add_cancel] at h

private theorem total_error {A b : ℕ} (hp : A%2 = b%2) (hb : 0 < b) :
    AtLeast (leadVal A b + 1)
      (coeffIntegral (quotient A b) - mainTerm A b (first b)) := by
  have htail : AtLeast (leadVal A b + 1)
      (coeffIntegral (C ((-2 : ℤ)^b) * tailPoly ((A+b)/2))) := by
    rw [coeffIntegral_scale, tailPoly_integral]
    push_cast
    have := lead_lt A hb
    exact ((neg_two_bound b).mul (tail_bound _)).weaken (by omega)
  have hrest : AtLeast (leadVal A b + 1)
      (∑ k ∈ (range b).erase (first b), coeffIntegral (quotientTerm A b k)) := by
    apply bound_sum
    intro k hk
    obtain ⟨hne, hin⟩ := mem_erase.mp hk
    exact other_error hp (mem_range.mp hin) hne
  have hfirst := odd_error hp (first_lt hb) (first_odd hp)
  rw [quotient, map_add, map_sum,
    ← Finset.add_sum_erase (range b) _ (mem_range.mpr (first_lt hb))]
  convert (hfirst.add hrest).add htail using 1
  ring

theorem integral_value {A b : ℕ} (hp : A%2 = b%2) (hb : 0 < b) :
    coeffIntegral (quotient A b) ≠ 0 ∧
      padicValRat 2 (coeffIntegral (quotient A b)) = leadVal A b := by
  have h := total_error hp hb
  rw [← main_first hp hb] at h
  have e := dominant (main_nonzero A (first_lt hb)) h
  rwa [add_sub_cancel, main_first hp hb] at e

private theorem den_eq (x : ℚ) :
    multiplicity 2 x.den = (-padicValRat 2 x).toNat := by
  rw [padicValRat_def]
  rcases x.num_or_den_zero_padicVal Nat.prime_two with h | h <;> omega

/-- The constant remainder and quotient are uniquely determined by the polynomial identity. -/
theorem quotient_unique {A b : ℕ} (hp : A%2 = b%2) (S : ℤ[X]) (c : ℤ)
    (hS : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    S = quotient A b ∧ c = residue A b := by
  have h := hS.symm.trans (quotient_identity hp)
  have he : (1+X^2) * (S - quotient A b) = C (residue A b - c) := by
    rw [mul_sub, map_sub]
    linear_combination h
  have hs : S = quotient A b := by
    by_contra hn
    have hd := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_mul D_nonzero (sub_ne_zero.mpr hn),
      D_degree, Polynomial.natDegree_C] at hd
    omega
  rw [hs] at h
  exact ⟨hs, Polynomial.C_injective (add_left_cancel h)⟩

theorem residue_abs (A b : ℕ) : (residue A b).natAbs = 2^b := by
  rw [residue, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  norm_num

private theorem residue_data (A b : ℕ) :
    (residue A b : ℚ) ≠ 0 ∧ padicValRat 2 (residue A b : ℚ) = b := by
  have h : residue A b ≠ 0 := by
    apply Int.natAbs_ne_zero.mp
    rw [residue_abs]
    positivity
  refine ⟨Int.cast_ne_zero.mpr h, ?_⟩
  rw [padicValRat.of_int, padicValInt, residue_abs, Nat.multiplicity_prime_pow]

/-- Exact dyadic valuation of the coefficient integral of any such quotient. -/
theorem coefficient_value {A b : ℕ} (hp : A%2 = b%2) (hb : 0 < b) (S : ℤ[X]) (c : ℤ)
    (hS : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    (∑ k ∈ range (A+2*b), (S.coeff k : ℚ) / ((k : ℚ)+1)) ≠ 0 ∧
      padicValRat 2 (∑ k ∈ range (A+2*b), (S.coeff k : ℚ) / ((k : ℚ)+1)) = leadVal A b := by
  obtain ⟨hs, hc⟩ := quotient_unique hp S c hS
  rw [hc] at hS
  rw [← coeffIntegral_sum S (polynomial_degree A hb S hS), hs]
  exact integral_value hp hb

/-- Exact 2-adic exponent in the reduced denominator, including the truncation at zero. -/
theorem coefficient_denominator {A b : ℕ} (hp : A%2 = b%2) (hb : 0 < b) (S : ℤ[X]) (c : ℤ)
    (hS : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    multiplicity 2 (-4 * (∑ k ∈ range (A+2*b), (S.coeff k : ℚ) / ((k : ℚ)+1)) /
        (c : ℚ)).den = ((b : ℤ) - 2 - leadVal A b).toNat := by
  obtain ⟨hn, hv⟩ := coefficient_value hp hb S c hS
  obtain ⟨_, hc⟩ := quotient_unique hp S c hS
  obtain ⟨hr, hrv⟩ := residue_data A b
  have h4 : (-4 : ℚ) ≠ 0 := by norm_num
  rw [hc, den_eq, padicValRat.div (mul_ne_zero h4 hn) hr, padicValRat.mul h4 hn,
    padicValRat.neg, val_four, hv, hrv]
  omega

/-- General lower bound independent of A. -/
theorem coefficient_denominator_lower {A b : ℕ} (hp : A%2 = b%2) (hb : 0 < b)
    (S : ℤ[X]) (c : ℤ) (hS : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    b - 2 - Nat.log 2 b ≤
      multiplicity 2 (-4 * (∑ k ∈ range (A+2*b), (S.coeff k : ℚ) / ((k : ℚ)+1)) /
        (c : ℚ)).den := by
  rw [coefficient_denominator hp hb S c hS]
  have := multiplicity_le_nat_log (p := 2) b
  have := lead_le A b
  omega

theorem power_dvd_denominator {A b : ℕ} (hp : A%2 = b%2) (hb : 0 < b)
    (S : ℤ[X]) (c : ℤ) (hS : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    2 ^ (b - 2 - Nat.log 2 b) ∣
      (-4 * (∑ k ∈ range (A+2*b), (S.coeff k : ℚ) / ((k : ℚ)+1)) / (c : ℚ)).den :=
  (multiplicity_dvd_iff_le (Rat.den_nz _)).mpr (coefficient_denominator_lower hp hb S c hS)

/-! Exhaustiveness of the exponent class. Squaring the identity detects the sign of the
remainder without evaluating integer polynomials at a complex number. -/

private theorem square_identity {A B : ℕ} (S : ℤ[X]) (c : ℤ)
    (hS : X^A * (1-X)^B = (1+X^2)*S + C c) :
    X^(2*A) * (1-X)^(2*B) =
      (1+X^2) * ((1+X^2)*S^2 + 2*S*C c) + C (c^2) := by
  rw [Nat.mul_comm 2 A, Nat.mul_comm 2 B, pow_mul X A, pow_mul (1-X : ℤ[X]) B,
    ← mul_pow, hS, map_pow]
  ring

/-- The sign of the remainder of the square forces A and b to have the same parity. -/
theorem parity_of_identity {A b : ℕ} (S : ℤ[X]) (c : ℤ)
    (hS : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    A%2 = b%2 := by
  have h := (quotient_unique (A := 2*A) (b := 2*b) (by omega)
    _ _ (square_identity S c hS)).2
  by_contra hp
  have ho : Odd (A+b) := ⟨(A+b)/2, by omega⟩
  rw [residue, show (2*A+2*b)/2 = A+b by omega, ho.neg_one_pow, mul_neg_one,
    pow_mul (-2 : ℤ), show (-2 : ℤ)^2 = 4 by norm_num] at h
  have hc := sq_nonneg c
  have hn : (0 : ℤ) < 4^b := by positivity
  omega

/-- Exactly the exponent pairs having an integer quotient and constant remainder. -/
theorem constant_remainder_iff (A B : ℕ) :
    (∃ (S : ℤ[X]) (c : ℤ), X^A * (1-X)^B = (1+X^2)*S + C c) ↔
      B%2 = 0 ∧ A%2 = (B/2)%2 := by
  constructor
  · rintro ⟨S,c,hS⟩
    have he := parity_of_identity (A := 2*A) (b := B) _ _ (square_identity S c hS)
    have h : B%2 = 0 := by omega
    refine ⟨h, parity_of_identity S c ?_⟩
    rwa [show 2*(B/2) = B by omega]
  · rintro ⟨he,hp⟩
    refine ⟨quotient A (B/2), residue A (B/2), ?_⟩
    have h := quotient_identity hp
    rwa [show 2*(B/2) = B by omega] at h

/-- The lower bound for any nonconstant power of (1-X) admitting a constant remainder. -/
theorem all_denominators_lower {A B : ℕ} (hB : 0 < B) (S : ℤ[X]) (c : ℤ)
    (hS : X^A * (1-X)^B = (1+X^2)*S + C c) :
    B/2 - 2 - Nat.log 2 (B/2) ≤
      multiplicity 2 (-4 * (∑ k ∈ range (A+B), (S.coeff k : ℚ) / ((k : ℚ)+1)) /
        (c : ℚ)).den := by
  obtain ⟨he,hp⟩ := (constant_remainder_iff A B).mp ⟨S,c,hS⟩
  have h : 2*(B/2) = B := by omega
  have e := coefficient_denominator_lower hp (by omega) S c (by rwa [h])
  rwa [h] at e

/-- The exact denominator for any B > 0 admitting a constant remainder. -/
theorem all_denominators {A B : ℕ} (hB : 0 < B) (S : ℤ[X]) (c : ℤ)
    (hS : X^A * (1-X)^B = (1+X^2)*S + C c) :
    multiplicity 2 (-4 * (∑ k ∈ range (A+B), (S.coeff k : ℚ) / ((k : ℚ)+1)) /
        (c : ℚ)).den = ((↑(B/2) : ℤ) - 2 - leadVal A (B/2)).toNat := by
  obtain ⟨he,hp⟩ := (constant_remainder_iff A B).mp ⟨S,c,hS⟩
  have h : 2*(B/2) = B := by omega
  have e := coefficient_denominator hp (by omega) S c (by rwa [h])
  rwa [h] at e

/-- Pointwise form for the real integral estimate, valid over every commutative ring. -/
theorem evaluate_identity {R : Type*} [CommRing R] {A b : ℕ} (hb : 0 < b)
    (S : ℤ[X]) (c : ℤ) (hS : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    ∀ x : R, x^A * (1-x)^(2*b) =
      (1+x^2) * (∑ k ∈ range (A+2*b), (S.coeff k : R) * x^k) + (c : R) := by
  have hc := (quotient_unique (parity_of_identity S c hS) S c hS).2
  have hd : S.natDegree < A+2*b := polynomial_degree A hb S (by rwa [← hc])
  intro x
  have h := congrArg (eval₂RingHom (Int.castRingHom R) x) hS
  rw [map_mul, map_pow, map_pow, map_sub, map_one, map_add, map_mul,
    map_add, map_one, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C] at h
  rw [eval₂_eq_sum, Polynomial.sum_over_range' S (by simp) (A+2*b) hd] at h
  exact h

/-- Absolute value of the constant in the real integral estimate. -/
theorem constant_abs {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {A b : ℕ}
    (S : ℤ[X]) (c : ℤ) (hS : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    |(c : R)| = 2^b := by
  have hc := (quotient_unique (parity_of_identity S c hS) S c hS).2
  rw [← Int.cast_abs, ← Nat.cast_natAbs, hc, residue_abs, Nat.cast_pow, Nat.cast_ofNat]

end PiDyadicParity
