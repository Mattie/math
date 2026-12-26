import OAI.NumberTheory.PiExponent.SameBase.Main
import OAI.NumberTheory.PiExponent.SameBase.PartlySmoothArithmetic
import OAI.NumberTheory.PiExponent.SameBase.PartlySmoothParameters

/-!
# Partly smooth denominators: approximations of π by fractions `p / (c * g ^ n)`

Fix a base `g ≥ 2` and `0 ≤ δ ≤ 1`. Consider the denominators `q = c * g ^ n` whose cofactor
satisfies `1 ≤ c ≤ q ^ δ`. For every exponent `ν > 1 + δ`, all such fractions with `q` large
satisfy `|π - p / q| > q ^ (-ν)`.

* `δ = 0` forces `c = 1`, and the statement is Theorem A (`pi_power_base_lower_bound`); see
  `powerBaseLowerBound_of_partlySmooth`.
* `δ = 1` allows every denominator (take `n = 0`), and the statement is the bound for
  exponents above `2` that OpenAI proved (`OAI.PiExponent.main`); see
  `allDenominators_of_partlySmooth`.

The proof follows `SameBase/Main.lean`. The hypothesis `c ≤ q ^ δ` says that `g` carries at
least the share `U = 1 - δ` of `log q`: `n * log g ≥ U * log q`. The arithmetic lower bound of
`PartlySmoothArithmetic.lean` then has main term

  `-(1 - U * B * (1 - label ratio)) + (1 - U) * meanRowWeight`,

and the term `(1 - U) * meanRowWeight` is kept in the comparison with OpenAI's analytic upper
bound (`partlySmooth_determinant_bounds_inconsistent`). The interpolation statement and the
analytic upper bound are used exactly as OpenAI proved them, for exponents above `1`.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

open Filter Topology
open DeterminantContradiction

/-- The statement for a real `x`: for every base `g ≥ 2`, every `0 ≤ δ ≤ 1` and every exponent
`ν > 1 + δ`, all fractions `p / (c * g ^ n)` with `1 ≤ c ≤ (c * g ^ n) ^ δ` and `c * g ^ n`
large are further from `x` than `(c * g ^ n) ^ (-ν)`. -/
def PartlySmoothLowerBound (x : ℝ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν → ∃ Q : ℕ, ∀ c n : ℕ, 1 ≤ c →
    Q ≤ c * g ^ n → (c : ℝ) ≤ ((c : ℝ) * (g : ℝ) ^ n) ^ δ → ∀ p : ℤ,
      ((c : ℝ) * (g : ℝ) ^ n) ^ (-ν) < |x - (p : ℝ) / ((c : ℝ) * (g : ℝ) ^ n)|

/-- At `δ = 0` the statement is Theorem A's statement. -/
theorem powerBaseLowerBound_of_partlySmooth (x : ℝ) (h : PartlySmoothLowerBound x) :
    PowerBaseLowerBound x := by
  intro g hg ν hν
  obtain ⟨Q, hQ⟩ := h g hg 0 ν le_rfl zero_le_one (by linarith)
  refine ⟨Q, fun n hn p => ?_⟩
  have hpow : Q ≤ 1 * g ^ n := by
    rw [one_mul]
    calc Q ≤ n := hn
      _ ≤ 2 ^ n := Nat.lt_two_pow_self.le
      _ ≤ g ^ n := Nat.pow_le_pow_left hg n
  have h1 := hQ 1 n le_rfl hpow (by simp) p
  rw [Nat.cast_one, one_mul] at h1
  exact h1

/-- At `δ = 1` the statement covers every denominator, for exponents above `2`. -/
theorem allDenominators_of_partlySmooth (x : ℝ) (h : PartlySmoothLowerBound x) :
    ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      (q : ℝ) ^ (-ν) < |x - (p : ℝ) / (q : ℝ)| := by
  intro ν hν
  obtain ⟨Q, hQ⟩ := h 2 le_rfl 1 ν zero_le_one le_rfl (by linarith)
  refine ⟨max Q 1, fun q hq p => ?_⟩
  have hq1 : 1 ≤ q := (le_max_right _ _).trans hq
  have hQq : Q ≤ q * 2 ^ 0 := by
    rw [pow_zero, mul_one]
    exact (le_max_left _ _).trans hq
  have h1 := hQ q 0 hq1 hQq (by simp) p
  rw [pow_zero, mul_one] at h1
  exact h1

/-- Comparison of the lower bound for the share `U` with OpenAI's analytic upper bound. Here
`s` stands for `B * (1 - label ratio)` and `b` for the mean row weight. The lower bound keeps
the term `(1 - U) * b`. Compare `sameBase_determinant_bounds_inconsistent` (`U = 1`) and
`determinant_bounds_inconsistent` (`U = 0`). -/
theorem partlySmooth_determinant_bounds_inconsistent
    (nu theta x tau b U s ear ean err collision d : ℝ)
    (hnu : 1 ≤ nu) (hU0 : 0 ≤ U) (hU1 : U ≤ 1) (hs : 0 ≤ s) (hb0 : 0 ≤ b) (hb : b ≤ theta)
    (htau : tau ≤ U * s + (1 - U) * theta)
    (hgap : ear + ean + err < nu * (x - theta) - (1 - tau))
    (hcollision : 1 + ear + ean + err < collision)
    (hlower : -(1 - U * s) + (1 - U) * b - ear ≤ d)
    (hupper : d ≤ ean + err + max (-collision) (-nu * (x - b))) : False := by
  rcases le_total (-collision) (-nu * (x - b)) with h | h
  · rw [max_eq_right h] at hupper
    have hkey : 0 ≤ (nu - 1 + U) * (theta - b) := mul_nonneg (by linarith) (by linarith)
    linarith
  · rw [max_eq_left h] at hupper
    have h1 : 0 ≤ U * s := mul_nonneg hU0 hs
    have h2 : 0 ≤ (1 - U) * b := mul_nonneg (by linarith) hb0
    linarith

/-- **Eventual form of the lower bound.** For admissible data whose denominators are
`c * g ^ n` with `g` carrying at least the share `U` of their logarithms, and any `s` below
`B * (1 - 2 * (m + 1) * K * B ^ m)`, every nonzero full-row minor of large degree satisfies
the arithmetic lower bound with main term `-(1 - U * s) + (1 - U) * actualMean`. -/
theorem eventually_partlySmooth_lower_bound {nu : ℝ} (d : FixedData nu) (g : ℕ) (hg : 1 ≤ g)
    (U : ℝ) (hU : 0 ≤ U)
    (hshare : ∀ i, ∃ c n : ℕ, d.q i = c * g ^ n ∧
      U * Real.log (d.q i) ≤ (n : ℝ) * Real.log g) (s : ℝ)
    (hs : s < (d.base.B : ℝ) *
      (1 - 2 * ((d.m : ℝ) + 1) * (d.K : ℝ) * (d.base.B : ℝ) ^ d.m)) :
    ∀ᶠ H : ℝ in atTop, ∀ selection : Row d H → Column d H,
      (actualMinor d H selection).det ≠ 0 →
      -(1 - U * s) + (1 - U) * actualMean d H - (d.arithmeticError + U / d.wstar) ≤
        Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H) := by
  choose c n hcn hsh using fun i : Fin d.m => hshare i.val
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
  filter_upwards [hlim'.eventually (lt_mem_nhds hs), eventually_gt_atTop (0 : ℝ)]
    with H hratio hH
  intro selection hdet
  have hh := selectedMinor_partlySmooth_arithmetic_lower_bound
    (finiteNumerators d) (finiteDenominators d) g hg c n hcn U hU hsh
    (finiteDenominators_two_le d)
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
  have hmean : actualMean d H = MatrixArithmetic.meanRowWeight d.K (d.v0 : ℝ)
      (d.base.theta : ℝ) (finiteDenominators d) H := rfl
  rw [hgoal, hmean]
  have hUs := mul_le_mul_of_nonneg_left hratio.le hU
  unfold AdmissibleParameters.arithmeticError
  linarith

/-- **Partly smooth denominators.** For every base `g ≥ 2`, every `0 ≤ δ ≤ 1` and every
exponent `ν > 1 + δ`, all fractions `p / (c * g ^ n)` with `1 ≤ c ≤ (c * g ^ n) ^ δ` and
`c * g ^ n` large are further from `π` than `(c * g ^ n) ^ (-ν)`. -/
theorem pi_partly_smooth_lower_bound : PartlySmoothLowerBound Real.pi := by
  classical
  intro g hg δ ν hδ0 hδ1 hν
  by_contra hcon
  push Not at hcon
  have hν1 : 1 < ν := by linarith
  have hνpos : 0 < ν := by linarith
  have hU0 : 0 ≤ 1 - δ := by linarith
  have hU1 : 1 - δ ≤ 1 := by linarith
  obtain ⟨P, γ, hγpos, hγhalf, hτ⟩ := exists_partlySmooth_parameters ν δ hδ0 hν
  obtain ⟨Q0, hQ0⟩ := exists_nat_gt (Real.exp (8 / γ))
  -- the assumed approximations have denominators in the family and are large
  have hbad : ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ ((∃ c n : ℕ, 1 ≤ c ∧ q = c * g ^ n ∧ (c : ℝ) ≤ (q : ℝ) ^ δ) ∧ Q0 ≤ q) ∧
        |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) := by
    intro Q
    obtain ⟨c, n, hc, hQ, hcδ, p, hp⟩ := hcon (max Q Q0)
    refine ⟨p, c * g ^ n, (le_max_left _ _).trans hQ,
      ⟨⟨c, n, hc, rfl, ?_⟩, (le_max_right _ _).trans hQ⟩, ?_⟩
    · rw [Nat.cast_mul, Nat.cast_pow]
      exact hcδ
    · rw [Nat.cast_mul, Nat.cast_pow]
      exact hp
  obtain ⟨d, hdP, hGood, hlabel⟩ := exists_admissible_parameters_of_base_of_pred ν
    Arithmetic.lcmConstant collisionConstant P
    (fun q => (∃ c n : ℕ, 1 ≤ c ∧ q = c * g ^ n ∧ (c : ℝ) ≤ (q : ℝ) ^ δ) ∧ Q0 ≤ q)
    (γ / 8) (by positivity) hνpos
    Arithmetic.lcmConstant_pos collisionConstant_pos hbad
  rw [← hdP] at hτ hlabel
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
  -- the rounding loss of the shift cost, `(1 - δ) / wstar`, is at most `γ / 8`
  have hw' : (1 - δ) / d.wstar ≤ γ / 8 := by
    have h := mul_le_mul hU1 hwstar hwpos.le zero_le_one
    rw [one_mul] at h
    rwa [div_eq_mul_one_div]
  have hw'0 : 0 ≤ (1 - δ) / d.wstar := div_nonneg hU0 d.wstar_pos.le
  -- the base `g` carries at least the share `1 - δ` of each `log (d.q i)`
  have hshare : ∀ i, ∃ c n : ℕ, d.q i = c * g ^ n ∧
      (1 - δ) * Real.log (d.q i) ≤ (n : ℝ) * Real.log g := by
    intro i
    obtain ⟨⟨c, n, hc, hq, hcδ⟩, _⟩ := hGood i
    refine ⟨c, n, hq, ?_⟩
    have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
    have hgpos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
    have hqnat : 0 < d.q i := by
      rw [hq]
      exact Nat.mul_pos hc (pow_pos (by omega) n)
    have hqpos : (0 : ℝ) < (d.q i : ℝ) := by exact_mod_cast hqnat
    have hlogc : Real.log c ≤ δ * Real.log (d.q i) := by
      have h := Real.log_le_log hcpos hcδ
      rwa [Real.log_rpow hqpos] at h
    have hlogq : Real.log (d.q i) = Real.log c + (n : ℝ) * Real.log g := by
      rw [hq, Nat.cast_mul, Nat.cast_pow, Real.log_mul hcpos.ne' (pow_pos hgpos n).ne',
        Real.log_pow]
    linarith
  -- the main term: `s` stands for `B * (1 - label ratio)`
  have hlabel0 : 0 ≤ 2 * ((d.m : ℝ) + 1) * (d.K : ℝ) * (d.base.B : ℝ) ^ d.m := by positivity
  have hs : (d.base.B : ℝ) * (1 - γ / 8) < (d.base.B : ℝ) *
      (1 - 2 * ((d.m : ℝ) + 1) * (d.K : ℝ) * (d.base.B : ℝ) ^ d.m) :=
    mul_lt_mul_of_pos_left (by linarith) hBpos
  have hs0 : 0 ≤ (d.base.B : ℝ) * (1 - γ / 8) := mul_nonneg hBpos.le (by linarith)
  have hUB : (1 - δ) * (d.base.B : ℝ) ≤ 1 := by
    have h := mul_le_mul hU1 hB1.le hBpos.le zero_le_one
    rwa [one_mul] at h
  have hUBγ : (1 - δ) * (d.base.B : ℝ) * (γ / 8) ≤ γ / 8 :=
    mul_le_of_le_one_left (by positivity) hUB
  have htau : d.base.tau + (1 - δ) / d.wstar ≤
      (1 - δ) * ((d.base.B : ℝ) * (1 - γ / 8)) + (1 - (1 - δ)) * (d.base.theta : ℝ) := by
    rw [hτ]
    linarith
  obtain ⟨error, herror, hupper⟩ := LiteralAnalytic.analyticAggregate ν hν1 d
  have hlower := eventually_partlySmooth_lower_bound d g (by omega) (1 - δ) hU0 hshare
    ((d.base.B : ℝ) * (1 - γ / 8)) hs
  -- error bookkeeping
  have hgap := d.error_sum_lt_gap
  have hsum : Tendsto (fun H : ℝ =>
      d.arithmeticError + (1 - δ) / d.wstar + d.analyticError + error H)
      atTop (𝓝 (d.arithmeticError + (1 - δ) / d.wstar + d.analyticError + 0)) :=
    tendsto_const_nhds.add herror
  have hsmall : ∀ᶠ H : ℝ in atTop,
      d.arithmeticError + (1 - δ) / d.wstar + d.analyticError + error H <
        ν * ((d.base.A : ℝ) * (1 - d.base.eta) - d.base.theta) -
          (1 - (d.base.tau + (1 - δ) / d.wstar)) :=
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
      (1 + (d.arithmeticError + (1 - δ) / d.wstar) + d.analyticError + error H)) atTop
      (𝓝 (collisionLimit d -
        (1 + (d.arithmeticError + (1 - δ) / d.wstar) + d.analyticError + 0))) :=
    (tendsto_collisionRate d).sub (tendsto_const_nhds.add herror)
  have hlarge : ∀ᶠ H : ℝ in atTop, 0 < collisionRate d H -
      (1 + (d.arithmeticError + (1 - δ) / d.wstar) + d.analyticError + error H) :=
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
    exact partlySmooth_determinant_bounds_inconsistent ν d.base.theta
      ((d.base.A : ℝ) * (1 - d.base.eta)) (d.base.tau + (1 - δ) / d.wstar) (actualMean d H)
      (1 - δ) ((d.base.B : ℝ) * (1 - γ / 8))
      (d.arithmeticError + (1 - δ) / d.wstar) d.analyticError (error H) (collisionRate d H)
      (Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H))
      hν1.le hU0 hU1 hs0 hb.1 hb.2 htau hsmall (by linarith) (hlower selection hdet')
      (hupper selection hdet')
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hcontradiction
  obtain ⟨H, hLH, hsurj⟩ := AdmissibleMatrixInterpolation.globalInterpolation ν hν1 d L
  exact hL H hLH hsurj

/-- The statement for `π`, written out in Mathlib terms only. For a base `g ≥ 2`, a number
`0 ≤ δ ≤ 1` and an exponent `ν > 1 + δ`, every fraction `p / (c * g ^ n)` whose cofactor
satisfies `1 ≤ c ≤ (c * g ^ n) ^ δ` and whose denominator is at least `Q` is further from `π`
than `(c * g ^ n) ^ (-ν)`. -/
theorem partly_smooth_main :
  ∀ g : ℕ, 2 ≤ g → ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν → ∃ Q : ℕ, ∀ c n : ℕ, 1 ≤ c →
    Q ≤ c * g ^ n → (c : ℝ) ≤ ((c : ℝ) * (g : ℝ) ^ n) ^ δ → ∀ p : ℤ,
      ((c : ℝ) * (g : ℝ) ^ n) ^ (-ν) < |Real.pi - (p : ℝ) / ((c : ℝ) * (g : ℝ) ^ n)| :=
  pi_partly_smooth_lower_bound

end SameBase

end PiExponent

end OAI
