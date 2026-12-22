module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
The sign of the compressed polynomial integral, using only its integer identity.
The linear lift has integral coefficients. Thus its value on [0,1] is at most the
sum of their squares, including the case b = 0.
-/

namespace PiSign

open Polynomial Finset

variable {a b : ℕ} {T L : ℤ[X]}

private theorem quotient_degree (hab : 0 < a + b) (hL : L.natDegree ≤ 1)
    (hT : (1 + X^2) * T = X^a * (1 - X)^b * L - C (2^b)) :
    T.natDegree < a + b := by
  by_cases hz : T = 0
  · simpa [hz] using hab
  have hd : (1 + X^2 : ℤ[X]).natDegree = 2 := by rw [natDegree_one_add, natDegree_X_pow]
  have hne : (1 + X^2 : ℤ[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    omega
  have hsub : (1 - X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
  have hb : ((1 - X : ℤ[X])^b).natDegree ≤ b := by
    rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left b hsub
  have h : ((1 + X^2) * T).natDegree ≤ a + b + 1 := by
    rw [hT]
    refine (natDegree_sub_le ..).trans (max_le ?_ (by simp))
    refine (natDegree_mul_le ..).trans (Nat.add_le_add ?_ hL)
    exact (natDegree_mul_le ..).trans (Nat.add_le_add (by rw [natDegree_X_pow]) hb)
  rw [natDegree_mul hne hz, hd] at h
  omega

private theorem eval_identity {R : Type*} [CommRing R] (hL : L.natDegree ≤ 1)
    (hT : (1 + X^2) * T = X^a * (1 - X)^b * L - C (2^b)) (x : R) :
    (1 + x^2) * aeval x T =
      x^a * (1 - x)^b * ((L.coeff 0 : R) + (L.coeff 1 : R) * x) - 2^b := by
  have he : aeval x L = (L.coeff 0 : R) + (L.coeff 1 : R) * x := by
    rw [aeval_eq_sum_range' (show L.natDegree < 2 by omega)]
    simp [sum_range_succ, zsmul_eq_mul]
  simpa [he, map_ofNat] using congrArg (aeval x : ℤ[X] →ₐ[ℤ] R) hT

-- Evaluate at i. Multiplicativity of normSq isolates the two integer coefficients.
private theorem norm_identity (hL : L.natDegree ≤ 1)
    (hT : (1 + X^2) * T = X^a * (1 - X)^b * L - C (2^b)) :
    (L.coeff 0 : ℝ)^2 + (L.coeff 1 : ℝ)^2 = 2^b := by
  open Complex in
  have he : I^a * (1 - I)^b * ((L.coeff 0 : ℂ) + (L.coeff 1 : ℂ) * I) = 2^b := by
    apply sub_eq_zero.mp
    rw [← eval_identity hL hT]
    simp [I_sq]
  have hn := congrArg Complex.normSq he
  have hI : Complex.normSq (1 - Complex.I) = 2 := by norm_num [Complex.normSq_apply]
  have h2 : Complex.normSq 2 = 2 * 2 := by norm_num [Complex.normSq_apply]
  have hlin : Complex.normSq ((L.coeff 0 : ℂ) + (L.coeff 1 : ℂ) * Complex.I) =
      (L.coeff 0 : ℝ)^2 + (L.coeff 1 : ℝ)^2 := by simp [Complex.normSq_apply, sq]
  rw [map_mul, map_mul, map_pow, map_pow, Complex.normSq_I, hI, hlin,
    one_pow, one_mul, map_pow, h2, mul_pow] at hn
  exact mul_left_cancel₀ (by positivity : (2 : ℝ)^b ≠ 0) hn

private theorem int_le_sq (z : ℤ) : (z : ℝ) ≤ (z : ℝ)^2 := by
  have he : z ≤ z^2 := by
    rcases le_or_gt z 0 with h | h
    · exact h.trans (sq_nonneg z)
    · have : 1 ≤ z := by omega
      nlinarith
  exact_mod_cast he

private theorem linear_le (hL : L.natDegree ≤ 1)
    (hT : (1 + X^2) * T = X^a * (1 - X)^b * L - C (2^b))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (L.coeff 0 : ℝ) + (L.coeff 1 : ℝ) * x ≤ 2^b := by
  rw [← norm_identity hL hT]
  refine add_le_add (int_le_sq _) ?_
  rcases le_total (L.coeff 1 : ℝ) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hx.1).trans (sq_nonneg _)
  · exact (mul_le_of_le_one_right h hx.2).trans (int_le_sq _)

private theorem eval_nonpos (hL : L.natDegree ≤ 1)
    (hT : (1 + X^2) * T = X^a * (1 - X)^b * L - C (2^b))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : aeval x T ≤ 0 := by
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hz : 1 - x ≤ 1 := sub_le_self _ hx.1
  have hw : x^a * (1 - x)^b ≤ 1 :=
    (mul_le_of_le_one_left (pow_nonneg hy _) (pow_le_one₀ hx.1 hx.2)).trans
      (pow_le_one₀ hy hz)
  apply nonpos_of_mul_nonpos_right (a := 1 + x^2) _ (by positivity)
  rw [eval_identity hL hT]
  apply sub_nonpos.mpr
  exact (mul_le_mul_of_nonneg_left (linear_le hL hT hx)
    (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg hy _))).trans
    (mul_le_of_le_one_left (by positivity) hw)

-- Either the factor x^a vanishes at 0 or (1 - x)^b vanishes at 1.
private theorem eval_neg_at_endpoint (hab : 0 < a + b) (hL : L.natDegree ≤ 1)
    (hT : (1 + X^2) * T = X^a * (1 - X)^b * L - C (2^b)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, aeval x T < 0 := by
  have hzero : ∃ x ∈ Set.Icc (0 : ℝ) 1, x^a * (1 - x)^b = 0 := by
    by_cases ha : a = 0
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [sub_self, zero_pow (by omega : b ≠ 0), mul_zero]⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [zero_pow ha, zero_mul]⟩
  obtain ⟨x, hx, he⟩ := hzero
  refine ⟨x, hx, neg_of_mul_neg_right (a := 1 + x^2) ?_ (by positivity)⟩
  rw [eval_identity hL hT, he, zero_mul, zero_sub]
  exact neg_neg_of_pos (by positivity)

private theorem eval_as_sum {n : ℕ} (hd : T.natDegree < n) (x : ℝ) :
    aeval x T = ∑ k ∈ range n, (T.coeff k : ℝ) * x^k := by
  rw [aeval_eq_sum_range' hd]
  simp only [zsmul_eq_mul]

-- Use the full range from the integer degree bound, including any trailing zeros.
private theorem integral_eq_sum {n : ℕ} (hd : T.natDegree < n) :
    (∫ x in (0 : ℝ)..1, aeval x T) =
      ((∑ k ∈ range n, (T.coeff k : ℚ) / ((k : ℚ) + 1) : ℚ) : ℝ) := by
  simp_rw [eval_as_sum hd]
  rw [intervalIntegral.integral_finsetSum]
  · push_cast
    apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  · intro k _
    exact (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _

/-- The rational integral of every scaled small quotient satisfying the integer
identity is strictly negative whenever the sum of the exponents is positive. -/
theorem coefficientIntegral_neg (hab : 0 < a + b) (hL : L.natDegree ≤ 1)
    (hT : (1 + X^2) * T = X^a * (1 - X)^b * L - C (2^b)) :
    (∑ k ∈ range (a + b), (T.coeff k : ℚ) / ((k : ℚ) + 1)) < 0 := by
  have hd := quotient_degree hab hL hT
  have hc : Continuous (fun x : ℝ => aeval x T) := by
    simp_rw [eval_as_sum hd]
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_id.pow k))
  have hn := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun _ => 0) (by norm_num : (0 : ℝ) < 1)
    hc.continuousOn continuous_const.continuousOn
    (fun _ hx => eval_nonpos hL hT ⟨hx.1.le, hx.2⟩) (eval_neg_at_endpoint hab hL hT)
  rw [integral_eq_sum hd] at hn
  simp only [intervalIntegral.integral_zero] at hn
  exact_mod_cast hn

-- Each exponent may be zero separately. For the last pair the integral is −3/2.
example : (∑ k ∈ range (1 + 0), ((-1 : ℤ[X]).coeff k : ℚ) / ((k : ℚ) + 1)) < 0 :=
  coefficientIntegral_neg (a := 1) (b := 0) (L := -X) (by decide) (by simp) (by simp; ring)

example : (∑ k ∈ range (0 + 1), ((-1 : ℤ[X]).coeff k : ℚ) / ((k : ℚ) + 1)) < 0 :=
  coefficientIntegral_neg (a := 0) (b := 1) (L := 1 + X) (by decide) (by simp) (by simp; ring)

example : (∑ k ∈ range (1 + 1), ((X - 2 : ℤ[X]).coeff k : ℚ) / ((k : ℚ) + 1)) < 0 :=
  coefficientIntegral_neg (a := 1) (b := 1) (L := 1 - X) (by decide)
    ((natDegree_sub_le ..).trans (by simp)) (by simp; ring)

end PiSign
