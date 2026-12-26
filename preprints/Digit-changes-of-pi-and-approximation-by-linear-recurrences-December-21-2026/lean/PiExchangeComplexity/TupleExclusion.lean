import PiExchangeComplexity.Data
import OAI.NumberTheory.PiExponent.SameBase.PartlySmoothMain

namespace PiExchange
open OAI PiExponent SameBase DeterminantContradiction Filter Topology

set_option maxHeartbeats 800000 in
/-- Theorem C. Written pairs need neither coprimality nor distinctness. -/
theorem tupleExclusion (a g : ℕ) (hg : 2 ≤ g) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (p : Fin (dim a) → ℤ) (q : Fin (dim a) → ℕ)
    (bad : ∀ i, Exceptional a g δ (p i) (q i)) (sep : Chain a q) : False := by
  classical
  let ν := 1 + δ + u a
  obtain ⟨tp,ts,ut⟩ := t_bounds a
  have hν1 : 1 < ν := by unfold ν; linarith
  have hU0 : 0 ≤ 1 - δ := by linarith
  have hU1 : 1 - δ ≤ 1 := by linarith
  have small : t a^2 ≤ 1/4 := by nlinarith
  have hΛ : Arithmetic.lcmConstant ≤ 6 := by
    unfold Arithmetic.lcmConstant
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  obtain ⟨d,hGood,hτ,hlabel,hwstar⟩ :=
    admissible a g δ Arithmetic.lcmConstant hδ0 hδ1 Arithmetic.lcmConstant_pos hΛ p q bad sep
  have hB1 := d.base.B_lt_one
  have hBpos := d.base.B_pos
  have hwpos : 0 < 1 / d.wstar := one_div_pos.mpr d.wstar_pos
  -- The remaining comparison follows SameBase.PartlySmoothMain at this fixed tuple.
  -- the rounding loss of the shift cost, `(1 - δ) / wstar`, is at most `t a ^ 2`
  have hw' : (1 - δ) / d.wstar ≤ t a ^ 2 := by
    have h := mul_le_mul hU1 hwstar hwpos.le zero_le_one
    rw [one_mul] at h
    rwa [div_eq_mul_one_div]
  have hw'0 : 0 ≤ (1 - δ) / d.wstar := div_nonneg hU0 d.wstar_pos.le
  -- the base `g` carries at least the share `1 - δ` of each `log (d.q i)`
  have hshare : ∀ i, ∃ c n : ℕ, d.q i = c * g ^ n ∧
      (1 - δ) * Real.log (d.q i) ≤ (n : ℝ) * Real.log g := by
    intro i
    obtain ⟨c, n, hc, hq, hcδ⟩ := hGood i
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
  have hs : (d.base.B : ℝ) * (1 - t a ^ 2) < (d.base.B : ℝ) *
      (1 - 2 * ((d.m : ℝ) + 1) * (d.K : ℝ) * (d.base.B : ℝ) ^ d.m) :=
    mul_lt_mul_of_pos_left (by linarith) hBpos
  have hs0 : 0 ≤ (d.base.B : ℝ) * (1 - t a ^ 2) := mul_nonneg hBpos.le (by linarith)
  have hUB : (1 - δ) * (d.base.B : ℝ) ≤ 1 := by
    have h := mul_le_mul hU1 hB1.le hBpos.le zero_le_one
    rwa [one_mul] at h
  have hUBγ : (1 - δ) * (d.base.B : ℝ) * (t a ^ 2) ≤ t a ^ 2 :=
    mul_le_of_le_one_left (by positivity) hUB
  have htau : d.base.tau + (1 - δ) / d.wstar ≤
      (1 - δ) * ((d.base.B : ℝ) * (1 - t a ^ 2)) + (1 - (1 - δ)) * (d.base.theta : ℝ) := by
    rw [hτ]
    linarith
  obtain ⟨error, herror, hupper⟩ := LiteralAnalytic.analyticAggregate ν hν1 d
  have hlower := eventually_partlySmooth_lower_bound d g (by omega) (1 - δ) hU0 hshare
    ((d.base.B : ℝ) * (1 - t a ^ 2)) hs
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
      (1 - δ) ((d.base.B : ℝ) * (1 - t a ^ 2))
      (d.arithmeticError + (1 - δ) / d.wstar) d.analyticError (error H) (collisionRate d H)
      (Real.log ‖(actualMinor d H selection).det‖ / ((actualRowCount d H : ℝ) * H))
      hν1.le hU0 hU1 hs0 hb.1 hb.2 htau hsmall (by linarith) (hlower selection hdet')
      (hupper selection hdet')
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hcontradiction
  obtain ⟨H, hLH, hsurj⟩ := AdmissibleMatrixInterpolation.globalInterpolation ν hν1 d L
  exact hL H hLH hsurj

end PiExchange
