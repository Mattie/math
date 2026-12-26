import Mathlib

/-!
# Same-base strengthening of the π-exponent theorem: target statements

**Status: candidate statements. Nothing in this file proves them.**

OpenAI's theorem (`OAI.PiExponent.main`) says that for every `ν > 2` the inequality
`|π - p / q| ≥ q ^ (-ν)` holds for all large `q`. The candidate result stated here restricts the
denominators to powers of one integer base `g` and lowers the exponent threshold from `2` to `1`.

* `PowerBaseLowerBound x` is Theorem A of `HANDOFF.md`, for a real number `x`.
* `DigitRunBound x` is Corollary B: long runs of the digit `0` or of the digit `g - 1` in the
  base-`g` expansion of `x` are eventually impossible.

Both are stated with Mathlib definitions only. The file also proves one sanity fact,
`exists_within_inv_pow`: the exponent `1` itself can never be beaten, so `1 < ν` is the best
possible hypothesis in `PowerBaseLowerBound`.

This file is an addition to OpenAI's library made on a local branch. It is not part of
OpenAI's release.
-/

namespace OAI

namespace PiExponent

namespace SameBase

/-- Theorem A (candidate). For every base `g ≥ 2` and exponent `ν > 1`, all fractions `p / g ^ n`
with `n` large are further from `x` than `(g ^ n) ^ (-ν)`. -/
def PowerBaseLowerBound (x : ℝ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ ν : ℝ, 1 < ν → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
    ((g : ℝ) ^ n) ^ (-ν) < |x - (p : ℝ) / (g : ℝ) ^ n|

/-- Corollary B (candidate). For a nonnegative real `x`, the `k`-th base-`g` digit after the point
is `⌊x * g ^ k⌋₊ % g`. The statement: for every `ε > 0` and all large `n`, the digits in positions
`n + 1, …, n + ⌈ε * n⌉₊` are not all `0` and not all `g - 1`. -/
def DigitRunBound (x : ℝ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∃ k : ℕ, n < k ∧ k ≤ n + ⌈ε * n⌉₊ ∧ ⌊x * (g : ℝ) ^ k⌋₊ % g ≠ 0) ∧
    (∃ k : ℕ, n < k ∧ k ≤ n + ⌈ε * n⌉₊ ∧ ⌊x * (g : ℝ) ^ k⌋₊ % g ≠ g - 1)

/-- Sanity check on the shape of `PowerBaseLowerBound`: rounding `x * g ^ n` down gives a
fraction within `(g ^ n) ^ (-1)` of `x`, for every `n`. So the conclusion of
`PowerBaseLowerBound` fails at `ν = 1` for every real number. -/
theorem exists_within_inv_pow (x : ℝ) (g : ℕ) (hg : 2 ≤ g) (n : ℕ) :
    ∃ p : ℤ, |x - (p : ℝ) / (g : ℝ) ^ n| ≤ ((g : ℝ) ^ n) ^ (-(1 : ℝ)) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hpos : (0 : ℝ) < (g : ℝ) ^ n := pow_pos hg0 n
  refine ⟨⌊x * (g : ℝ) ^ n⌋, ?_⟩
  have h1 := Int.floor_le (x * (g : ℝ) ^ n)
  have h2 := Int.lt_floor_add_one (x * (g : ℝ) ^ n)
  have hrew : x - (⌊x * (g : ℝ) ^ n⌋ : ℝ) / (g : ℝ) ^ n =
      (x * (g : ℝ) ^ n - ⌊x * (g : ℝ) ^ n⌋) / (g : ℝ) ^ n := by
    field_simp
  rw [Real.rpow_neg_one, hrew, abs_of_nonneg (div_nonneg (by linarith) hpos.le),
    inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

/-- `PowerBaseLowerBound` cannot be extended to the exponent `1`. -/
theorem not_eventually_inv_pow_lt (x : ℝ) (g : ℕ) (hg : 2 ≤ g) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
      ((g : ℝ) ^ n) ^ (-(1 : ℝ)) < |x - (p : ℝ) / (g : ℝ) ^ n| := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hp⟩ := exists_within_inv_pow x g hg N
  exact absurd (hN N le_rfl p) (not_lt.mpr hp)

end SameBase

end PiExponent

end OAI
