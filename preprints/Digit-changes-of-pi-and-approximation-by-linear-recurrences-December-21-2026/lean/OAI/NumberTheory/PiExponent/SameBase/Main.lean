import OAI.NumberTheory.PiExponent.Approximation.AdmissibleMatrixGeometry
import OAI.NumberTheory.PiExponent.Approximation.InterpolationConsequence
import OAI.NumberTheory.PiExponent.SameBase.CountingLimit
import OAI.NumberTheory.PiExponent.SameBase.Digits
import OAI.NumberTheory.PiExponent.SameBase.SameBaseParameters
import OAI.NumberTheory.PiExponent.SameBase.Statement

/-!
# Theorem A: approximations of π by fractions `p / g ^ n`

For every base `g ≥ 2` and exponent `ν > 1`, all fractions `p / g ^ n` with `n` large satisfy
`|π - p / g ^ n| > (g ^ n) ^ (-ν)`.

The proof follows OpenAI's proof of `OAI.PiExponent.main` with one change. Its three
ingredients are

* the interpolation statement (`AdmissibleMatrixInterpolation.globalInterpolation`),
* the analytic upper bound (`LiteralAnalytic.analyticAggregate`),
* the arithmetic lower bound,

and the first two are used here exactly as OpenAI proved them, for exponents above `1`. The
arithmetic lower bound is replaced by the same-base bound of `ArithmeticBound.lean` (Lemma C),
whose main term is `-(1 - tau)` with `tau` close to `B` instead of `-(1 - meanRowWeight)`.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

open Filter Topology
open DeterminantContradiction

/-- Comparison of the same-base lower bound with OpenAI's analytic upper bound. Compare
`determinant_bounds_inconsistent`, where the lower bound is `-(1 - b) - ear ≤ d`. -/
theorem sameBase_determinant_bounds_inconsistent
    (nu theta x tau b ear ean err collision d : ℝ)
    (hnu : 0 ≤ nu) (htau : 0 ≤ tau) (hb : b ≤ theta)
    (hgap : ear + ean + err < nu * (x - theta) - (1 - tau))
    (hcollision : 1 + ear + ean + err < collision)
    (hlower : -(1 - tau) - ear ≤ d)
    (hupper : d ≤ ean + err + max (-collision) (-nu * (x - b))) : False := by
  have hmono : nu * (x - theta) ≤ nu * (x - b) :=
    mul_le_mul_of_nonneg_left (by linarith) hnu
  rcases le_total (-collision) (-nu * (x - b)) with h | h
  · rw [max_eq_right h] at hupper
    linarith
  · rw [max_eq_left h] at hupper
    linarith

/-- The limiting label ratio in terms of the admissible data. -/
theorem labelRatioLimit_eq {nu : ℝ} (d : FixedData nu) :
    ((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.B : ℝ) ^ d.m /
        ((d.w0 : ℝ) * (d.base.theta : ℝ) ^ d.m) =
      2 * ((d.m : ℝ) + 1) * (d.K : ℝ) * (d.base.B : ℝ) ^ d.m := by
  have hw0 := d.w0_pos
  have hv0 := d.v0_pos
  have hθ : 0 < (d.base.theta : ℝ) ^ d.m := pow_pos d.base.theta_pos _
  have hvol := d.volume_eq
  have hv : (d.v0 : ℝ) = 2 * (d.K : ℝ) * (d.w0 : ℝ) * (d.base.theta : ℝ) ^ d.m := by
    field_simp at hvol
    linarith
  rw [hv]
  field_simp

/-- **Lemma C, eventual form.** For same-base admissible data and any `tau1` below
`B * (1 - 2 * (m + 1) * K * B ^ m)`, every nonzero full-row minor of large degree satisfies the
arithmetic lower bound with main term `-(1 - tau1)`. -/
theorem eventually_sameBase_lower_bound {nu : ℝ} (d : FixedData nu) (g : ℕ) (hg : 1 ≤ g)
    (hpow : ∀ i, ∃ k : ℕ, d.q i = g ^ k) (tau1 : ℝ)
    (htau1 : tau1 < (d.base.B : ℝ) *
      (1 - 2 * ((d.m : ℝ) + 1) * (d.K : ℝ) * (d.base.B : ℝ) ^ d.m)) :
    ∀ᶠ H : ℝ in atTop, ∀ selection : Row d H → Column d H,
      (actualMinor d H selection).det ≠ 0 →
      -(1 - tau1) - (d.arithmeticError + 1 / d.wstar) ≤
        Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H) := by
  choose n hn using fun i : Fin d.m => hpow i.val
  have hK : 0 < d.K := Nat.zero_lt_of_lt d.K_pos
  have hw0 : (0 : ℚ) < d.w0 := by exact_mod_cast d.w0_pos
  have hv0 : (0 : ℚ) < d.v0 := by exact_mod_cast d.v0_pos
  have hθ : (0 : ℚ) < d.base.theta := by exact_mod_cast d.base.theta_pos
  have hB : (0 : ℚ) < d.base.B := by exact_mod_cast d.base.B_pos
  have hlim := tendsto_lowLabel_ratio d.K d.w0 d.v0 d.base.theta d.base.B
    (finiteDenominators d) hK hw0 hv0 hθ hB (finiteDenominators_two_le d)
  rw [labelRatioLimit_eq d] at hlim
  have hlim' : Tendsto (fun H : ℝ => (d.base.B : ℝ) *
      (1 - (lowLabelCount d.K (d.w0 : ℝ) (finiteDenominators d) (d.base.B : ℝ) H : ℝ) /
        MatrixCounting.rowCount d.K d.v0 d.base.theta (finiteDenominators d) H)) atTop
      (𝓝 ((d.base.B : ℝ) *
        (1 - 2 * ((d.m : ℝ) + 1) * (d.K : ℝ) * (d.base.B : ℝ) ^ d.m))) :=
    (hlim.const_sub 1).const_mul _
  filter_upwards [hlim'.eventually (lt_mem_nhds htau1), eventually_gt_atTop (0 : ℝ)]
    with H hratio hH
  intro selection hdet
  have hh := selectedMinor_sameBase_arithmetic_lower_bound
    (finiteNumerators d) (finiteDenominators d) g hg n hn (finiteDenominators_two_le d)
    hK d.w0_pos d.v0_pos d.base.theta_pos d.F0_pos.le hH d.wstar_pos
    (fun i => by rw [logWeights_eq]; exact d.wstar_lower i) d.base.B_pos.le selection hdet
  simp only [logWeights_eq] at hh
  have hcard : (Fintype.card (InterpolationMatrix.Row d.K (d.v0 : ℝ) (d.base.theta : ℝ)
      (MatrixArithmetic.logWeights (finiteDenominators d)) H) : ℝ) =
      MatrixCounting.rowCount d.K d.v0 d.base.theta (finiteDenominators d) H := rfl
  rw [hcard] at hh
  have hgoal : Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H) =
      Real.log ‖(MatrixArithmetic.selectedMinor d.K (d.w0 : ℝ) (d.v0 : ℝ) (d.base.theta : ℝ)
        d.F0 H (finiteNumerators d) (finiteDenominators d) selection).det‖ /
        (MatrixCounting.rowCount d.K d.v0 d.base.theta (finiteDenominators d) H * H) := rfl
  rw [hgoal]
  unfold AdmissibleParameters.arithmeticError
  linarith

/-- **Theorem A.** For every base `g ≥ 2` and every exponent `ν > 1`, all fractions `p / g ^ n`
with `n` large are further from `π` than `(g ^ n) ^ (-ν)`. -/
theorem pi_power_base_lower_bound : PowerBaseLowerBound Real.pi := by
  classical
  intro g hg ν hν
  by_contra hcon
  push Not at hcon
  have hνpos : 0 < ν := by linarith
  obtain ⟨P, γ, hγpos, hγB, hτ⟩ := exists_sameBase_parameters ν hν
  obtain ⟨Q0, hQ0⟩ := exists_nat_gt (Real.exp (8 / γ))
  -- the assumed approximations have denominators that are powers of `g` and are large
  have hbad : ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ ((∃ k : ℕ, q = g ^ k) ∧ Q0 ≤ q) ∧
        |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) := by
    intro Q
    obtain ⟨n, hn, p, hp⟩ := hcon (max Q Q0)
    have hpow : max Q Q0 ≤ g ^ n :=
      calc max Q Q0 ≤ n := hn
        _ ≤ 2 ^ n := Nat.lt_two_pow_self.le
        _ ≤ g ^ n := Nat.pow_le_pow_left hg n
    refine ⟨p, g ^ n, (le_max_left _ _).trans hpow,
      ⟨⟨n, rfl⟩, (le_max_right _ _).trans hpow⟩, ?_⟩
    simpa using hp
  obtain ⟨d, hdP, hGood, hlabel⟩ := exists_admissible_parameters_of_base_of_pred ν
    Arithmetic.lcmConstant collisionConstant P
    (fun q => (∃ k : ℕ, q = g ^ k) ∧ Q0 ≤ q) (γ / 8) (by positivity) hνpos
    Arithmetic.lcmConstant_pos collisionConstant_pos hbad
  rw [← hdP] at hγB hτ hlabel
  have hB1 : (d.base.B : ℝ) < 1 := d.base.B_lt_one
  have hBpos : 0 < (d.base.B : ℝ) := d.base.B_pos
  -- the smallest weight is large: `1 / wstar ≤ γ / 8`
  have hwstar : 1 / d.wstar ≤ γ / 8 := by
    obtain ⟨i, hi⟩ := d.wstar_attained
    have hqi : (Q0 : ℝ) ≤ (d.q i.val : ℝ) := by exact_mod_cast (hGood i.val).2
    have hexp : Real.exp (8 / γ) < (d.q i.val : ℝ) := lt_of_lt_of_le hQ0 hqi
    have hlog : 8 / γ < Real.log (d.q i.val) := by
      simpa using Real.log_lt_log (Real.exp_pos _) hexp
    have hceil : Real.log (d.q i.val) ≤ d.wstar := by
      rw [hi, d.x_log i.val]
      exact Nat.le_ceil _
    have h8 : 8 / γ < d.wstar := lt_of_lt_of_le hlog hceil
    have h8' : 8 < d.wstar * γ := (div_lt_iff₀ hγpos).mp h8
    rw [div_le_iff₀ d.wstar_pos]
    linarith
  have hwpos : 0 < 1 / d.wstar := one_div_pos.mpr d.wstar_pos
  -- the main term of the same-base lower bound
  have hlabel0 : 0 ≤ 2 * ((d.m : ℝ) + 1) * (d.K : ℝ) * (d.base.B : ℝ) ^ d.m := by positivity
  have htau1 : d.base.tau + 1 / d.wstar < (d.base.B : ℝ) *
      (1 - 2 * ((d.m : ℝ) + 1) * (d.K : ℝ) * (d.base.B : ℝ) ^ d.m) := by
    rw [hτ]
    nlinarith
  have htau0 : 0 ≤ d.base.tau + 1 / d.wstar := by
    rw [hτ]
    linarith
  obtain ⟨error, herror, hupper⟩ := LiteralAnalytic.analyticAggregate ν hν d
  have hlower := eventually_sameBase_lower_bound d g (by omega) (fun i => (hGood i).1)
    (d.base.tau + 1 / d.wstar) htau1
  -- error bookkeeping
  have hgap := d.error_sum_lt_gap
  have hsum : Tendsto (fun H : ℝ => d.arithmeticError + 1 / d.wstar + d.analyticError + error H)
      atTop (𝓝 (d.arithmeticError + 1 / d.wstar + d.analyticError + 0)) :=
    tendsto_const_nhds.add herror
  have hsmall : ∀ᶠ H : ℝ in atTop,
      d.arithmeticError + 1 / d.wstar + d.analyticError + error H <
        ν * ((d.base.A : ℝ) * (1 - d.base.eta) - d.base.theta) -
          (1 - (d.base.tau + 1 / d.wstar)) :=
    hsum.eventually (Iio_mem_nhds (by linarith))
  have herr_half : d.arithmeticError + d.analyticError < 1 / 2 := by
    rw [d.error_sum_eq]
    have h1 := d.initial_margin
    have h2 := d.dimension_margin
    have h3 := d.weight_margin
    have h4 := d.epsilon_le_half
    linarith
  have hc2 : 2 < collisionLimit d := d.collision_margin
  have hdiff : Tendsto (fun H : ℝ => collisionRate d H -
      (1 + (d.arithmeticError + 1 / d.wstar) + d.analyticError + error H)) atTop
      (𝓝 (collisionLimit d - (1 + (d.arithmeticError + 1 / d.wstar) + d.analyticError + 0))) :=
    (tendsto_collisionRate d).sub (tendsto_const_nhds.add herror)
  have hlarge : ∀ᶠ H : ℝ in atTop, 0 < collisionRate d H -
      (1 + (d.arithmeticError + 1 / d.wstar) + d.analyticError + error H) :=
    hdiff.eventually (Ioi_mem_nhds (by linarith))
  have hcontradiction : ∀ᶠ H : ℝ in atTop,
      Function.Surjective (actualMatrix d H).mulVecLin → False := by
    filter_upwards [hsmall, hlarge, hupper, hlower, eventually_gt_atTop (0 : ℝ)]
      with H hsmall hlarge hupper hlower hH
    intro hsurj
    obtain ⟨selection, _hselection, hdet⟩ :=
      InterpolationMatrix.exists_full_row_minor_of_surjective (actualMatrix d H) hsurj
    have hdet' : (actualMinor d H selection).det ≠ 0 := hdet
    have hb := actualMean_bounds d H hH
    exact sameBase_determinant_bounds_inconsistent ν d.base.theta
      ((d.base.A : ℝ) * (1 - d.base.eta)) (d.base.tau + 1 / d.wstar) (actualMean d H)
      (d.arithmeticError + 1 / d.wstar) d.analyticError (error H) (collisionRate d H)
      (Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H))
      hνpos.le htau0 hb.2 hsmall (by linarith) (hlower selection hdet')
      (hupper selection hdet')
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hcontradiction
  obtain ⟨H, hLH, hsurj⟩ := AdmissibleMatrixInterpolation.globalInterpolation ν hν d L
  exact hL H hLH hsurj

/-- **Corollary B** for `π`: digit runs. -/
theorem pi_digit_run_bound : DigitRunBound Real.pi :=
  digitRunBound_of_powerBaseLowerBound Real.pi Real.pi_pos.le pi_power_base_lower_bound

/-- Theorem A and Corollary B for `π`, written out in Mathlib terms only. This is the statement
of the Comparator challenge `ComparatorChallenges/PiSameBase.lean`. -/
theorem main :
  (∀ g : ℕ, 2 ≤ g → ∀ ν : ℝ, 1 < ν → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℤ,
    ((g : ℝ) ^ n) ^ (-ν) < |Real.pi - (p : ℝ) / (g : ℝ) ^ n|) ∧
  (∀ g : ℕ, 2 ≤ g → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∃ k : ℕ, n < k ∧ k ≤ n + ⌈ε * n⌉₊ ∧ ⌊Real.pi * (g : ℝ) ^ k⌋₊ % g ≠ 0) ∧
    (∃ k : ℕ, n < k ∧ k ≤ n + ⌈ε * n⌉₊ ∧ ⌊Real.pi * (g : ℝ) ^ k⌋₊ % g ≠ g - 1)) :=
  ⟨pi_power_base_lower_bound, pi_digit_run_bound⟩

end SameBase

end PiExponent

end OAI
