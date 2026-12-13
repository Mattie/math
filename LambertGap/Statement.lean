module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The rational-base Lambert series and the precise statements of the paper. -/

namespace LambertGap

noncomputable section

/-- The Lambert series `∑ n ≥ 1, 1 / (x ^ n - 1)`. -/
def lambertValue (x : ℝ) : ℝ := ∑' n : ℕ, 1 / (x ^ (n + 1) - 1)

theorem lambertValue_eq_tsum_pnat (x : ℝ) :
    lambertValue x = ∑' n : ℕ+, 1 / (x ^ (n : ℕ) - 1) := by
  unfold lambertValue
  exact (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => 1 / (x ^ n - 1))).symm

theorem summable_lambertSeries {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => 1 / (x ^ (n + 1) - 1)) := by
  have hx0 : 0 < x := by linarith
  have hgeom : Summable (fun n : ℕ => (x⁻¹)^n) :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hx0.le) (inv_lt_one_of_one_lt₀ hx)
  have hmajor := hgeom.mul_left ((x - 1)⁻¹)
  apply hmajor.of_nonneg_of_le
  · intro n
    exact one_div_nonneg.mpr (sub_nonneg.mpr (one_le_pow₀ hx.le))
  · intro n
    have hpow : 1 ≤ x ^ n := one_le_pow₀ hx.le
    have hpos : 0 < (x - 1) * x ^ n := mul_pos (sub_pos.mpr hx) (pow_pos hx0 _)
    have hle : (x - 1) * x ^ n ≤ x ^ (n + 1) - 1 := by
      rw [pow_succ]
      linarith only [hpow, show (x - 1) * x ^ n = x ^ n * x - x ^ n by ring]
    calc
      1 / (x ^ (n + 1) - 1) ≤ 1 / ((x - 1) * x ^ n) := one_div_le_one_div_of_le hpos hle
      _ = (x - 1)⁻¹ * (x⁻¹)^n := by simp only [one_div, mul_inv, inv_pow]

/-- The exact decimal strict cutoff appearing in the manuscript. -/
def windowCutoff : ℝ := 5737198119 / 10000000000

/-- The intended general irrationality theorem, expressed as a proposition. -/
def IrrationalityInWindow : Prop :=
  ∀ a b : ℕ, 0 < b → b < a → Nat.Coprime a b →
    Real.log (b : ℝ) / Real.log (a : ℝ) < windowCutoff →
    Irrational (lambertValue ((a : ℝ) / (b : ℝ)))

theorem logRatio_lt_of_pow_lt {a b m n : ℕ} (hb : 0 < b) (hab : b < a) (hn : 0 < n)
    (hpow : b ^ n < a ^ m) :
    Real.log (b : ℝ) / Real.log (a : ℝ) < (m : ℝ) / n := by
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : (n : ℝ) * Real.log (b : ℝ) < (m : ℝ) * Real.log (a : ℝ) := by
    have hp : (b : ℝ) ^ n < (a : ℝ) ^ m := by exact_mod_cast hpow
    simpa only [Real.log_pow] using Real.log_lt_log (pow_pos hb' n) hp
  exact (div_lt_div_iff₀ (Real.log_pos ha) hn').mpr (by simpa only [mul_comm] using hlog)

set_option exponentiation.threshold 512 in
theorem witness_pow_lt : (28 : ℕ) ^ 312 < 333 ^ 179 := by decide

theorem witness_logRatio_lt : Real.log (28 : ℝ) / Real.log (333 : ℝ) < windowCutoff := by
  refine (logRatio_lt_of_pow_lt (by decide) (by decide) (by decide) witness_pow_lt).trans ?_
  norm_num [windowCutoff]

/-- The named case follows from the precise general statement. -/
theorem witness_of_irrationalityInWindow (h : IrrationalityInWindow) :
    Irrational (lambertValue ((333 : ℝ) / 28)) := by
  exact h 333 28 (by decide) (by decide) (by decide) witness_logRatio_lt

/-- The main irrationality statement of the combined preprint. -/
def IrrationalityInWiderRange : Prop :=
  ∀ a b : ℕ, 0 < b → b < a → Nat.Coprime a b → b ^ 406 < a ^ 233 →
    Irrational (lambertValue ((a : ℝ) / (b : ℝ)))

set_option exponentiation.threshold 512 in
theorem fortySixOverNine_pow_lt : (9 : ℕ) ^ 406 < 46 ^ 233 := by decide

set_option exponentiation.threshold 512 in
theorem threeThirtyThreeOverTwentyEight_pow_lt : (28 : ℕ) ^ 406 < 333 ^ 233 := by decide

/-- Both named examples follow from the exact main statement. -/
theorem witnesses_of_irrationalityInWiderRange (h : IrrationalityInWiderRange) :
    Irrational (lambertValue ((46 : ℝ) / 9)) ∧ Irrational (lambertValue ((333 : ℝ) / 28)) :=
  ⟨h 46 9 (by decide) (by decide) (by decide) fortySixOverNine_pow_lt,
    h 333 28 (by decide) (by decide) (by decide) threeThirtyThreeOverTwentyEight_pow_lt⟩

end

end LambertGap
