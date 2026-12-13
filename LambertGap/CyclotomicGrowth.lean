module

public import LambertGap.InfinityDegree
public import LambertGap.SignedEvaluation
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

@[expose] public section

/-! Compare the real logarithm of the signed clearer with its rational degree. -/
namespace LambertGap.RootLocal

open Finset Polynomial
open scoped BigOperators ArithmeticFunction.Moebius

private theorem cyclotomic_eval_pos {p : ℝ} (hp : 1 < p) (n : ℕ) :
    0 < (cyclotomic n ℝ).eval p :=
  (pow_pos (sub_pos.mpr hp) _).trans_le (sub_one_pow_totient_le_cyclotomic_eval hp n)

private theorem log_sub_degree_eq_moebius_sum {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 0 < n) :
    Real.log ((cyclotomic n ℝ).eval p) - n.totient * Real.log p =
      ∑ j ∈ n.divisorsAntidiagonal, (μ j.1 : ℝ) * Real.log (1 - (p⁻¹)^j.2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpos (k : ℕ) (hk : 0 < k) : 0 < p^k - 1 :=
    sub_pos.mpr (one_lt_pow₀ hp hk.ne')
  let f : ℕ → ℝ := fun n => Real.log ((cyclotomic n ℝ).eval p) - n.totient * Real.log p
  let g : ℕ → ℝ := fun n => Real.log (1 - (p⁻¹)^n)
  change f n = _
  symm
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).mp _ n hn
  intro k hk
  unfold f g
  rw [sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, Nat.sum_totient]
  have hprod : (∏ j ∈ k.divisors, (cyclotomic j ℝ).eval p) = p^k - 1 := by
    simpa only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] using
      congrArg (fun P : ℝ[X] => P.eval p) (prod_cyclotomic_eq_X_pow_sub_one hk ℝ)
  rw [← Real.log_prod (fun j _ => (cyclotomic_eval_pos hp j).ne'), hprod]
  have he : 1 - (p⁻¹)^k = (p^k-1)/p^k := by
    rw [inv_pow]
    field_simp
  rw [he, Real.log_div (hpos k hk).ne' (pow_pos hp0 k).ne', Real.log_pow]

private theorem abs_log_one_sub_pow_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (k : ℕ) (hk : 0 < k) :
    |Real.log (1 - q^k)| ≤ q^k / (1 - q) := by
  have hqk : 0 ≤ q^k := pow_nonneg hq _
  have hle : q^k ≤ q := by
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq1.le) hq
  have hpos : 0 < 1 - q^k := sub_pos.mpr (hle.trans_lt hq1)
  rw [abs_of_nonpos (Real.log_nonpos hpos.le (by linarith))]
  calc
    -Real.log (1 - q^k) ≤ q^k / (1 - q^k) := by
      have h := Real.one_sub_inv_le_log_of_pos hpos
      have he : (1 - q^k)⁻¹ - 1 = q^k / (1 - q^k) := by
        field_simp
        ring
      linarith only [h, he]
    _ ≤ q^k / (1 - q) :=
      div_le_div_of_nonneg_left hqk (sub_pos.mpr hq1) (by linarith)

/-- The logarithm of one cyclotomic evaluation differs from its degree times
the logarithm of the base by a bound independent of its order. -/
theorem abs_log_cyclotomic_sub_totient_mul_log_le {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 0 < n) :
    |Real.log ((cyclotomic n ℝ).eval p) - n.totient * Real.log p| ≤ (1 - p⁻¹)⁻¹ ^ 2 := by
  let q := p⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (zero_lt_one.trans hp).le
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hp
  rw [log_sub_degree_eq_moebius_sum hp hn]
  calc
    _ ≤ ∑ j ∈ n.divisorsAntidiagonal, |(μ j.1 : ℝ) * Real.log (1 - q^j.2)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ n.divisorsAntidiagonal, q^j.2 / (1 - q) := by
      apply sum_le_sum
      intro j hj
      have habs : |(μ j.1 : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) habs).trans
        (abs_log_one_sub_pow_le hq hq1 _ (Nat.pos_of_mem_divisors
          (Nat.snd_mem_divisors_of_mem_antidiagonal hj)))
    _ = ∑ j ∈ n.divisors, q^j / (1-q) := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ j => q^j / (1 - q))]
    _ ≤ _ := by
      have hs := (summable_geometric_of_lt_one hq hq1).sum_le_tsum n.divisors
        (fun k _ => pow_nonneg hq k)
      rw [tsum_geometric_of_lt_one hq hq1] at hs
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, pow_two]
      exact mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))

/-- A finite error bound for the signed product, even when allowances are negative. -/
theorem abs_log_signedCyclotomicValue_sub_intDegree_mul_log_le {p : ℝ} (hp : 1 < p)
    (L : ℕ) (allowance : ℕ → ℤ) :
    |Real.log (signedCyclotomicValue p L allowance) -
      (signedCyclotomic ℝ L allowance).intDegree * Real.log p| ≤
      (1 - p⁻¹)⁻¹ ^ 2 * ∑ i ∈ range L, |(allowance (i+1) : ℝ)| := by
  rw [signedCyclotomicValue, intDegree_signedCyclotomic,
    Real.log_prod (fun i _ => zpow_ne_zero _ (cyclotomic_eval_pos hp (i+1)).ne')]
  push_cast
  simp_rw [Real.log_zpow, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have he : (allowance (i+1) : ℝ) * Real.log ((cyclotomic (i+1) ℝ).eval p) -
      (↑(i+1).totient * (allowance (i+1) : ℝ)) * Real.log p =
      (allowance (i+1) : ℝ) *
        (Real.log ((cyclotomic (i+1) ℝ).eval p) - (i+1).totient * Real.log p) := by ring
  rw [he, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (abs_log_cyclotomic_sub_totient_mul_log_le hp (Nat.succ_pos i)) (abs_nonneg _)

end LambertGap.RootLocal
