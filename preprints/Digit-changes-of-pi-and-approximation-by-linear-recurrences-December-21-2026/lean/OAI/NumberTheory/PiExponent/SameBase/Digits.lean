import OAI.NumberTheory.PiExponent.SameBase.Statement

/-!
# Corollary B: digit runs

For a nonnegative real `x`, the lower bound `PowerBaseLowerBound x` implies `DigitRunBound x`:
in every base `g ≥ 2` and for every `ε > 0`, the digits of `x` in positions
`n + 1, …, n + ⌈ε * n⌉₊` are, for all large `n`, neither all `0` nor all `g - 1`.

If those digits were all `0`, then `⌊x * g ^ (n + L)⌋₊ = g ^ L * ⌊x * g ^ n⌋₊`, so
`p = ⌊x * g ^ n⌋₊` gives `0 ≤ x - p / g ^ n < (g ^ (n + L))⁻¹`, which contradicts the lower
bound at the exponent `1 + ε`. The case of digits `g - 1` is the same with `p + 1`.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

/-- One step of the base-`g` expansion: the next floor is `g` times the current one plus the
next digit. -/
theorem floor_mul_pow_succ (x : ℝ) (g : ℕ) (hg : 0 < g) (k : ℕ) :
    ⌊x * (g : ℝ) ^ (k + 1)⌋₊ =
      g * ⌊x * (g : ℝ) ^ k⌋₊ + ⌊x * (g : ℝ) ^ (k + 1)⌋₊ % g := by
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hdiv : ⌊x * (g : ℝ) ^ (k + 1)⌋₊ / g = ⌊x * (g : ℝ) ^ k⌋₊ := by
    rw [← Nat.floor_div_natCast]
    congr 1
    field_simp
    ring
  rw [← hdiv]
  exact (Nat.div_add_mod _ _).symm

theorem floor_mul_pow_add_of_digits_zero (x : ℝ) (g : ℕ) (hg : 0 < g) (n L : ℕ)
    (hz : ∀ k, n < k → k ≤ n + L → ⌊x * (g : ℝ) ^ k⌋₊ % g = 0) :
    ⌊x * (g : ℝ) ^ (n + L)⌋₊ = g ^ L * ⌊x * (g : ℝ) ^ n⌋₊ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih' := ih (fun k hk hk' => hz k hk (by omega))
    rw [← Nat.add_assoc, floor_mul_pow_succ x g hg (n + L), ih',
      hz (n + L + 1) (by omega) (by omega)]
    ring

theorem floor_mul_pow_add_of_digits_top (x : ℝ) (g : ℕ) (hg : 0 < g) (n L : ℕ)
    (hz : ∀ k, n < k → k ≤ n + L → ⌊x * (g : ℝ) ^ k⌋₊ % g = g - 1) :
    ⌊x * (g : ℝ) ^ (n + L)⌋₊ + 1 = g ^ L * (⌊x * (g : ℝ) ^ n⌋₊ + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih' := ih (fun k hk hk' => hz k hk (by omega))
    rw [← Nat.add_assoc, floor_mul_pow_succ x g hg (n + L),
      hz (n + L + 1) (by omega) (by omega)]
    have hstep : g * ⌊x * (g : ℝ) ^ (n + L)⌋₊ + (g - 1) + 1 =
        g * (⌊x * (g : ℝ) ^ (n + L)⌋₊ + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hstep, ih', pow_succ]
    ring

/-- Comparison of the two exponents: `(g ^ (n + L))⁻¹ ≤ (g ^ n) ^ (-(1 + ε))` when `ε * n ≤ L`. -/
theorem inv_pow_add_le_rpow (g : ℕ) (hg : 2 ≤ g) (n L : ℕ) (ε : ℝ) (hL : ε * n ≤ L) :
    ((g : ℝ) ^ (n + L))⁻¹ ≤ ((g : ℝ) ^ n) ^ (-(1 + ε)) := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  have e1 : ((g : ℝ) ^ n) ^ (-(1 + ε)) = (g : ℝ) ^ ((n : ℝ) * (-(1 + ε))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg0]
  have e2 : ((g : ℝ) ^ (n + L))⁻¹ = (g : ℝ) ^ (-((n + L : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hg0, Real.rpow_natCast]
  rw [e1, e2]
  apply Real.rpow_le_rpow_of_exponent_le hg1
  push_cast
  nlinarith

/-- **Corollary B.** The lower bound for fractions `p / g ^ n` implies the digit-run bound. -/
theorem digitRunBound_of_powerBaseLowerBound (x : ℝ) (hx : 0 ≤ x)
    (h : PowerBaseLowerBound x) : DigitRunBound x := by
  intro g hg ε hε
  obtain ⟨N, hN⟩ := h g hg (1 + ε) (by linarith)
  have hg0 : 0 < g := by omega
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
  · by_contra hcon
    push Not at hcon
    have hfl := floor_mul_pow_add_of_digits_zero x g hg0 n ⌈ε * n⌉₊ hcon
    have hGn : (0 : ℝ) < (g : ℝ) ^ n := pow_pos hgR n
    have hGL : (0 : ℝ) < (g : ℝ) ^ ⌈ε * n⌉₊ := pow_pos hgR _
    have hlo : (⌊x * (g : ℝ) ^ n⌋₊ : ℝ) ≤ x * (g : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg hx hGn.le)
    have hhi : x * (g : ℝ) ^ (n + ⌈ε * n⌉₊) <
        (g : ℝ) ^ ⌈ε * n⌉₊ * (⌊x * (g : ℝ) ^ n⌋₊ : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (x * (g : ℝ) ^ (n + ⌈ε * n⌉₊))
      rw [hfl] at this
      push_cast at this
      exact this
    rw [pow_add] at hhi
    have hnonneg : 0 ≤ x - (⌊x * (g : ℝ) ^ n⌋₊ : ℝ) / (g : ℝ) ^ n := by
      rw [sub_nonneg, div_le_iff₀ hGn]
      exact hlo
    have hlt : x - (⌊x * (g : ℝ) ^ n⌋₊ : ℝ) / (g : ℝ) ^ n <
        ((g : ℝ) ^ (n + ⌈ε * n⌉₊))⁻¹ := by
      rw [pow_add, inv_eq_one_div, lt_div_iff₀ (mul_pos hGn hGL)]
      have hmul : (x - (⌊x * (g : ℝ) ^ n⌋₊ : ℝ) / (g : ℝ) ^ n) *
          ((g : ℝ) ^ n * (g : ℝ) ^ ⌈ε * n⌉₊) =
          x * ((g : ℝ) ^ n * (g : ℝ) ^ ⌈ε * n⌉₊) -
            (g : ℝ) ^ ⌈ε * n⌉₊ * (⌊x * (g : ℝ) ^ n⌋₊ : ℝ) := by
        field_simp
      rw [hmul]
      linarith
    have hA := hN n hn (⌊x * (g : ℝ) ^ n⌋₊ : ℤ)
    rw [Int.cast_natCast, abs_of_nonneg hnonneg] at hA
    have hexp := inv_pow_add_le_rpow g hg n ⌈ε * n⌉₊ ε (Nat.le_ceil _)
    linarith
  · by_contra hcon
    push Not at hcon
    have hfl := floor_mul_pow_add_of_digits_top x g hg0 n ⌈ε * n⌉₊ hcon
    have hGn : (0 : ℝ) < (g : ℝ) ^ n := pow_pos hgR n
    have hGL : (0 : ℝ) < (g : ℝ) ^ ⌈ε * n⌉₊ := pow_pos hgR _
    have hnn : 0 ≤ x * (g : ℝ) ^ (n + ⌈ε * n⌉₊) := mul_nonneg hx (pow_pos hgR _).le
    have hflR : (⌊x * (g : ℝ) ^ (n + ⌈ε * n⌉₊)⌋₊ : ℝ) + 1 =
        (g : ℝ) ^ ⌈ε * n⌉₊ * ((⌊x * (g : ℝ) ^ n⌋₊ : ℝ) + 1) := by
      exact_mod_cast hfl
    have hhi : x * (g : ℝ) ^ (n + ⌈ε * n⌉₊) <
        (g : ℝ) ^ ⌈ε * n⌉₊ * ((⌊x * (g : ℝ) ^ n⌋₊ : ℝ) + 1) := by
      rw [← hflR]
      exact Nat.lt_floor_add_one _
    have hlo : (g : ℝ) ^ ⌈ε * n⌉₊ * ((⌊x * (g : ℝ) ^ n⌋₊ : ℝ) + 1) - 1 ≤
        x * (g : ℝ) ^ (n + ⌈ε * n⌉₊) := by
      rw [← hflR]
      have := Nat.floor_le hnn
      linarith
    rw [pow_add] at hhi hlo
    have hpos : 0 ≤ ((⌊x * (g : ℝ) ^ n⌋₊ : ℝ) + 1) / (g : ℝ) ^ n - x := by
      rw [sub_nonneg, le_div_iff₀ hGn]
      nlinarith
    have hle : ((⌊x * (g : ℝ) ^ n⌋₊ : ℝ) + 1) / (g : ℝ) ^ n - x ≤
        ((g : ℝ) ^ (n + ⌈ε * n⌉₊))⁻¹ := by
      rw [pow_add, inv_eq_one_div, le_div_iff₀ (mul_pos hGn hGL)]
      have hmul : (((⌊x * (g : ℝ) ^ n⌋₊ : ℝ) + 1) / (g : ℝ) ^ n - x) *
          ((g : ℝ) ^ n * (g : ℝ) ^ ⌈ε * n⌉₊) =
          (g : ℝ) ^ ⌈ε * n⌉₊ * ((⌊x * (g : ℝ) ^ n⌋₊ : ℝ) + 1) -
            x * ((g : ℝ) ^ n * (g : ℝ) ^ ⌈ε * n⌉₊) := by
        field_simp
      rw [hmul]
      linarith
    have hA := hN n hn ((⌊x * (g : ℝ) ^ n⌋₊ + 1 : ℕ) : ℤ)
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, abs_sub_comm,
      abs_of_nonneg hpos] at hA
    have hexp := inv_pow_add_le_rpow g hg n ⌈ε * n⌉₊ ε (Nat.le_ceil _)
    linarith

end SameBase

end PiExponent

end OAI
