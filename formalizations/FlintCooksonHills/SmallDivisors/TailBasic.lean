import OAI.NumberTheory.PiExponent.Analysis.FlintSine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small divisors for rational shifts

The power lower bound is the uniform form of the exponent-two hypothesis.
A rational shift only changes the constant in this estimate. The comparison
between sine and distance to the nearest integer preserves both tail exponents.
-/

namespace SmallDivisors

open OAI.PiExponent

/-- Every positive power loss permits a uniform lower bound on the unshifted
distance to the nearest integer. -/
def HasPowerLowerBound (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    c * (n : ℝ) ^ (-1 - ε) ≤ integerDistance ((n : ℝ) * α)

noncomputable def distanceTerm (α : ℝ) (β : ℚ) (s t : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-s) * integerDistance ((n : ℝ) * α - (β : ℝ)) ^ (-t)

noncomputable def sineTerm (α : ℝ) (β : ℚ) (s t : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-s) * |Real.sin (Real.pi * ((n : ℝ) * α - (β : ℝ)))| ^ (-t)

theorem distanceTerm_nonneg (α : ℝ) (β : ℚ) (s t : ℝ) (n : ℕ) :
    0 ≤ distanceTerm α β s t n := by
  unfold distanceTerm
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (Real.rpow_nonneg (integerDistance_nonneg _) _)

theorem sineTerm_nonneg (α : ℝ) (β : ℚ) (s t : ℝ) (n : ℕ) :
    0 ≤ sineTerm α β s t n := by
  unfold sineTerm
  positivity

/-- Clearing the denominator compares a shifted return to an unshifted one
at an integer multiple of the index. -/
theorem shifted_distance_lower {α : ℝ} (hα : HasPowerLowerBound α)
    (β : ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      c * (n : ℝ) ^ (-1 - ε) ≤ integerDistance ((n : ℝ) * α - (β : ℝ)) := by
  obtain ⟨c, hc, h⟩ := hα ε hε
  have hb : (0 : ℝ) < β.den := Nat.cast_pos.mpr β.pos
  refine ⟨c * (β.den : ℝ) ^ (-1 - ε) / β.den, by positivity, ?_⟩
  intro n hn
  let z : ℤ := round ((n : ℝ) * α - (β : ℝ))
  have hcast : (β.den : ℝ) * (β : ℝ) = (β.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp
  have hcompare :
      integerDistance (((β.den * n : ℕ) : ℝ) * α) ≤
        (β.den : ℝ) * integerDistance ((n : ℝ) * α - (β : ℝ)) := by
    refine (integerDistance_le _ ((β.den : ℤ) * z + β.num)).trans_eq ?_
    push_cast
    rw [show (β.den : ℝ) * n * α - ((β.den : ℝ) * (z : ℝ) + β.num) =
      (β.den : ℝ) * ((n : ℝ) * α - (β : ℝ) - z) by rw [← hcast]; ring]
    rw [abs_mul, abs_of_pos hb]
    rfl
  have hbound := (h (β.den * n) (Nat.mul_pos β.pos hn)).trans hcompare
  rw [Nat.cast_mul, Real.mul_rpow hb.le (Nat.cast_nonneg n)] at hbound
  apply (mul_le_mul_iff_of_pos_right hb).mp
  calc
    (c * (β.den : ℝ) ^ (-1 - ε) / β.den * (n : ℝ) ^ (-1 - ε)) * β.den =
        c * ((β.den : ℝ) ^ (-1 - ε) * (n : ℝ) ^ (-1 - ε)) := by
      field_simp
    _ ≤ integerDistance ((n : ℝ) * α - (β : ℝ)) * (β.den : ℝ) := by
      rwa [mul_comm (integerDistance _)]

theorem shifted_distance_pos {α : ℝ} (hα : HasPowerLowerBound α)
    (β : ℚ) {n : ℕ} (hn : 0 < n) :
    0 < integerDistance ((n : ℝ) * α - (β : ℝ)) := by
  obtain ⟨c, hc, h⟩ := shifted_distance_lower hα β one_pos
  exact (mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).trans_le (h n hn)

/-- Subtracting an integer changes the sign of sine at most. The two
inequalities are the chord bound and the absolute-value bound for sine. -/
theorem sine_distance_comparison (x : ℝ) :
    2 * integerDistance x ≤ |Real.sin (Real.pi * x)| ∧
      |Real.sin (Real.pi * x)| ≤ Real.pi * integerDistance x := by
  let z : ℤ := round x
  let y : ℝ := Real.pi * (x - (z : ℝ))
  have hy : |y| = Real.pi * integerDistance x := by
    rw [show y = Real.pi * (x - (z : ℝ)) from rfl, abs_mul, abs_of_pos Real.pi_pos]
    rfl
  have hhalf : |y| ≤ Real.pi / 2 := by
    rw [hy, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left (integerDistance_le_half x) Real.pi_pos.le
  have hs : |Real.sin y| = |Real.sin (Real.pi * x)| := by
    rw [show y = Real.pi * x - (z : ℝ) * Real.pi by dsimp [y]; ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hchord := Real.mul_abs_le_abs_sin hhalf
  rw [hy, hs] at hchord
  constructor
  · calc
      2 * integerDistance x = 2 / Real.pi * (Real.pi * integerDistance x) := by
        field_simp
      _ ≤ _ := hchord
  · rw [← hs, ← hy]
    exact Real.abs_sin_le_abs

theorem sineTerm_comparison {α : ℝ} (hα : HasPowerLowerBound α)
    (β : ℚ) (s : ℝ) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    Real.pi ^ (-t) * distanceTerm α β s t n ≤ sineTerm α β s t n ∧
      sineTerm α β s t n ≤ (2 : ℝ) ^ (-t) * distanceTerm α β s t n := by
  let x : ℝ := (n : ℝ) * α - (β : ℝ)
  have hd : 0 < integerDistance x := shifted_distance_pos hα β hn
  obtain ⟨hl, hu⟩ := sine_distance_comparison x
  have hsin : 0 < |Real.sin (Real.pi * x)| := (by positivity :
    0 < 2 * integerDistance x).trans_le hl
  have he : -t ≤ 0 := by linarith
  have hl' := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 2 * integerDistance x) hl he
  have hu' := Real.rpow_le_rpow_of_nonpos hsin hu he
  rw [Real.mul_rpow Real.pi_pos.le hd.le] at hu'
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le] at hl'
  unfold sineTerm distanceTerm
  constructor
  · simpa only [x, mul_left_comm] using
      mul_le_mul_of_nonneg_left hu' (Real.rpow_nonneg (Nat.cast_nonneg n) (-s))
  · simpa only [x, mul_left_comm] using
      mul_le_mul_of_nonneg_left hl' (Real.rpow_nonneg (Nat.cast_nonneg n) (-s))

end SmallDivisors
