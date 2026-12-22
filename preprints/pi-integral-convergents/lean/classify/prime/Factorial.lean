module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Elementary estimates for a finite combination of logarithms of factorials.
The von Mangoldt expansion follows the argument of
PrimeNumberTheoremAnd/IEANTN/Chebyshev.lean, T.eq_sum_Lambda. -/

noncomputable section
namespace PiPrime
open Real Finset Chebyshev
open ArithmeticFunction hiding log

def T (x : ℝ) := ∑ n ∈ Ioc 0 ⌊x⌋₊, log (n : ℝ)
def F (x : ℝ) := x * log x - x + 1

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    F y + (x-y) * log y ≤ F x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at h
  unfold F
  linarith

lemma factorial_nat (n : ℕ) (hn : 1 ≤ n) :
    F n ≤ T n ∧ T n ≤ F n + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [T, F]
  | succ n hn ih =>
    have h : 0 < (n : ℝ) := by exact_mod_cast hn
    have ht : T ↑(n+1) = T n + log (↑n + 1) := by
      simp only [T, Nat.floor_natCast]
      rw [show Ioc 0 (n + 1) = insert (n+1) (Ioc 0 n) by
        ext k; simp only [mem_insert, mem_Ioc]; omega, sum_insert (by simp)]
      simp [add_comm]
    rw [ht, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith [tangent h (show 0 < (n:ℝ) + 1 by positivity)]
    · linarith [tangent (show 0 < (n:ℝ) + 1 by positivity) h]

lemma factorial_real (x : ℝ) (hx : 1 ≤ x) : |T x - F x| ≤ log x := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have h1 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have h := Nat.floor_le (show 0 ≤ x by linarith)
  have hp : 0 < (⌊x⌋₊:ℝ) := by linarith
  have hq : 0 < x := by linarith
  have ht := factorial_nat _ hn
  rw [show T ↑⌊x⌋₊ = T x by simp [T]] at ht
  rw [abs_le]
  constructor
  · linarith [tangent hp hq, mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le
      (log_nonneg hx)]
  · linarith [tangent hq hp, log_le_log hp h,
      mul_nonneg (sub_nonneg.mpr h) (log_nonneg h1)]

lemma T_expansion (x : ℝ) :
    T x = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (⌊x⌋₊ / n : ℕ) := by
  unfold T
  simp_rw [← log_apply, ← vonMangoldt_mul_zeta]
  rw [sum_Ioc_mul_zeta_eq_sum]
