-- Adapted for Lean 4.35 module visibility from OpenAI math 2c4c41bc28c6b9ea621a8ca587988cfff55c269c (Apache-2.0).
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Rat.Cast.Defs

@[expose] public section


namespace OAI

namespace InternalCatalan

open Polynomial
open scoped BigOperators

def barrierCoeffConv (a b : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2

theorem barrier_coeff_mul_eq_conv (p q : ℚ[X]) (a b : ℕ → ℚ)
    (hp : ∀ k, p.coeff k = a k) (hq : ∀ k, q.coeff k = b k) (n : ℕ) :
    (p * q).coeff n = barrierCoeffConv a b n := by
  rw [Polynomial.coeff_mul]
  unfold barrierCoeffConv
  apply Finset.sum_congr rfl
  intro ij hij
  rw [hp, hq]

end InternalCatalan

end OAI
