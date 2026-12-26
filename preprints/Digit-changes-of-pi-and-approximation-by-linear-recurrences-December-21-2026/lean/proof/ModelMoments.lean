import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact continuum moments for the capped square-root model. -/

open MeasureTheory Set intervalIntegral Real

namespace PiMixedExponents

noncomputable def cappedModel (z x : ℝ) : ℝ :=
  if x ≤ 0 then z else min (√x)⁻¹ z

private theorem capped_split {z : ℝ} (hz : 1 ≤ z) (k : ℕ) :
    (∫ x in (0 : ℝ)..1, cappedModel z x ^ k) =
      (z ^ 2)⁻¹ * z ^ k + ∫ x in (z ^ 2)⁻¹..1, ((√x)⁻¹)^k := by
  let c := (z ^ 2)⁻¹
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hsc : √c = z⁻¹ := by simp [c, Real.sqrt_inv, Real.sqrt_sq hz0.le]
  have left : EqOn (fun x => cappedModel z x ^ k) (fun _ => z^k) (uIoo 0 c) := by
    rw [uIoo_of_le hc.le]
    intro x hx
    have hi := inv_anti₀ (Real.sqrt_pos.2 hx.1) (Real.sqrt_le_sqrt hx.2.le)
    rw [hsc, inv_inv] at hi
    simp [cappedModel, not_le.2 hx.1, min_eq_right hi]
  have right : EqOn (fun x => cappedModel z x ^ k) (fun x => ((√x)⁻¹)^k) (uIoo c 1) := by
    rw [uIoo_of_le hc1]
    intro x hx
    have hi := inv_anti₀ (Real.sqrt_pos.2 hc) (Real.sqrt_le_sqrt hx.1.le)
    rw [hsc, inv_inv] at hi
    simp [cappedModel, not_le.2 (hc.trans hx.1), min_eq_left hi]
  have ha : IntervalIntegrable (fun _ : ℝ => z^k) volume 0 c :=
    continuous_const.intervalIntegrable _ _
  have hb : IntervalIntegrable (fun x : ℝ => ((√x)⁻¹)^k) volume c 1 := by
    refine ((continuous_sqrt.continuousOn.inv₀ ?_).pow k).intervalIntegrable
    intro x hx
    rw [uIcc_of_le hc1] at hx
    exact (Real.sqrt_pos.2 (hc.trans_le hx.1)).ne'
  change _ = c * z^k + _
  rw [← integral_add_adjacent_intervals (ha.congr_uIoo left.symm)
    (hb.congr_uIoo right.symm), integral_congr_uIoo left, integral_congr_uIoo right]
  simp [c]

theorem capped_mean {z : ℝ} (hz : 1 ≤ z) :
    (∫ x in (0 : ℝ)..1, cappedModel z x) = 2 - 1/z := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  rw [show (fun x => cappedModel z x) = (fun x => cappedModel z x ^ 1) by simp,
    capped_split hz]
  simp only [pow_one]
  let c := (z ^ 2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have he : (∫ x in c..1, (√x)⁻¹) = ∫ x in c..1, x ^ (-(1/2) : ℝ) := by
    apply integral_congr
    rw [uIcc_of_le hc1]
    intro x hx
    change (√x)⁻¹ = x ^ (-(1/2) : ℝ)
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (hc.le.trans hx.1)]
  change c * z + (∫ x in c..1, (√x)⁻¹) = _
  rw [he, integral_rpow (Or.inl (by norm_num))]
  norm_num [← Real.sqrt_eq_rpow]
  have hsc : √c = z⁻¹ := by simp [c, Real.sqrt_inv, Real.sqrt_sq hz0.le]
  rw [hsc]
  dsimp [c]
  field_simp
  ring

theorem capped_second_moment {z : ℝ} (hz : 1 ≤ z) :
    (∫ x in (0 : ℝ)..1, cappedModel z x ^ 2) = 1 + 2 * Real.log z := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  rw [capped_split hz]
  let c := (z ^ 2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have he : (∫ x in c..1, ((√x)⁻¹)^2) = ∫ x in c..1, x⁻¹ := by
    apply integral_congr
    rw [uIcc_of_le hc1]
    intro x hx
    change ((√x)⁻¹)^2 = x⁻¹
    rw [inv_pow, Real.sq_sqrt (hc.le.trans hx.1)]
  change c * z^2 + (∫ x in c..1, ((√x)⁻¹)^2) = _
  rw [he, integral_inv_of_pos hc zero_lt_one]
  dsimp [c]
  rw [inv_mul_cancel₀ (by positivity), one_div, inv_inv, Real.log_pow]
  norm_num

theorem cappedModel_nonneg {z : ℝ} (hz : 0 ≤ z) (x : ℝ) : 0 ≤ cappedModel z x := by
  unfold cappedModel
  split_ifs
  · exact hz
  · exact le_min (inv_nonneg.2 (Real.sqrt_nonneg _)) hz

theorem cappedModel_antitone (z : ℝ) : Antitone (cappedModel z) := by
  intro x y hxy
  unfold cappedModel
  by_cases hx : x ≤ 0
  · rw [ite_eq_left hx]
    split_ifs <;> simp
  · have hx0 : 0 < x := lt_of_not_ge hx
    rw [ite_eq_right hx, ite_eq_right (not_le.2 (hx0.trans_le hxy))]
    exact min_le_min (inv_anti₀ (Real.sqrt_pos.2 hx0) (Real.sqrt_le_sqrt hxy)) le_rfl

private theorem mesh_error {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hf : Antitone f) (v : ℕ → ℝ)
    (hv : ∀ i < n, f (((i : ℝ) + 1) / n) ≤ v i ∧ v i ≤ f ((i : ℝ) / n)) :
    |(∑ i ∈ Finset.range n, v i) / n - (∫ x in (0 : ℝ)..1, f x)| ≤
      (f 0 - f 1) / n := by
  let a : ℕ → ℝ := fun i => (i : ℝ) / n
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = 1 := by simp [a, hn0.ne']
  have hstep (i : ℕ) : a (i+1) - a i = 1/n := by
    simp [a, Nat.cast_succ, add_div]
  have hle (i : ℕ) : a i ≤ a (i+1) := by
    have hh := hstep i
    linarith [show 0 < (1 : ℝ) / n by positivity]
  have hi (i : ℕ) : IntervalIntegrable f volume (a i) (a (i+1)) :=
    (hf.antitoneOn _).intervalIntegrable
  have hlo (i : ℕ) : f (a (i+1)) / n ≤ ∫ x in a i..a (i+1), f x := by
    have h := integral_mono_on (hle i) (continuous_const.intervalIntegrable _ _) (hi i)
      (fun x hx => hf hx.2 : ∀ x ∈ Icc (a i) (a (i+1)), f (a (i+1)) ≤ f x)
    simpa [intervalIntegral.integral_const, hstep, div_eq_mul_inv, mul_comm] using h
  have hhi (i : ℕ) : (∫ x in a i..a (i+1), f x) ≤ f (a i) / n := by
    have h := integral_mono_on (hle i) (hi i) (continuous_const.intervalIntegrable _ _)
      (fun x hx => hf hx.1 : ∀ x ∈ Icc (a i) (a (i+1)), f x ≤ f (a i))
    simpa [intervalIntegral.integral_const, hstep, div_eq_mul_inv, mul_comm] using h
  have hsum := sum_integral_adjacent_intervals (n := n) (fun i _ => hi i)
  rw [ha0, han] at hsum
  have hL := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => hlo i
  have hU := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => hhi i
  rw [hsum, ← Finset.sum_div] at hL hU
  have hvL := Finset.sum_le_sum fun i (hi : i ∈ Finset.range n) =>
    (show f (a (i+1)) ≤ v i by simpa [a, Nat.cast_succ] using (hv i (Finset.mem_range.1 hi)).1)
  have hvU := Finset.sum_le_sum fun i (hi : i ∈ Finset.range n) => (hv i (Finset.mem_range.1 hi)).2
  have hd : (∑ i ∈ Finset.range n, f (a i)) - (∑ i ∈ Finset.range n, f (a (i+1))) =
      f 0 - f 1 := by
    have he := Finset.sum_range_succ (f ∘ a) n
    have he' := Finset.sum_range_succ' (f ∘ a) n
    simp only [Function.comp_apply, ha0, han] at he he'
    linarith
  have hd' := congrArg (fun t : ℝ => t / n) hd
  simp only [sub_div] at hd'
  have hl := div_le_div_of_nonneg_right hvL hn0.le
  have hu := div_le_div_of_nonneg_right hvU hn0.le
  change (∑ i ∈ Finset.range n, v i) / n ≤ (∑ i ∈ Finset.range n, f (a i)) / n at hu
  rw [sub_div]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The clipped discrete moments differ from the corresponding integrals by
at most the endpoint variation divided by the number of cells. -/
theorem discrete_capped_moment {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 1 ≤ z) (k : ℕ) :
    |(∑ i ∈ Finset.range n,
      (min (2 * √(n : ℝ) * (√((i : ℝ) + 1) - √(i : ℝ))) z)^k) / n -
      (∫ x in (0 : ℝ)..1, cappedModel z x ^ k)| ≤ (z^k - 1) / n := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnonneg := cappedModel_nonneg (zero_le_one.trans hz)
  have hanti : Antitone (fun x => cappedModel z x ^ k) := fun x y hxy =>
    pow_le_pow_left₀ (hnonneg y) (cappedModel_antitone z hxy) k
  have h := mesh_error hn hanti
    (fun i => (min (2 * √(n : ℝ) * (√((i : ℝ) + 1) - √(i : ℝ))) z)^k) ?_
  · have h1 : cappedModel z 1 = 1 := by
      simp [cappedModel, min_eq_left hz, show ¬ (1 : ℝ) ≤ 0 by norm_num]
    have h0 : cappedModel z 0 = z := by simp [cappedModel]
    simpa only [h0, h1, one_pow] using h
  · intro i _
    let A := √((i : ℝ) + 1)
    let B := √(i : ℝ)
    let D := √(n : ℝ)
    have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
    have hB : 0 ≤ B := Real.sqrt_nonneg _
    have hAB : B ≤ A := Real.sqrt_le_sqrt (by linarith)
    have hD : 0 < D := Real.sqrt_pos.2 hn0
    have hprod : (A - B) * (A + B) = 1 := by
      have ha := Real.sq_sqrt (show 0 ≤ (i : ℝ) + 1 by positivity)
      have hb := Real.sq_sqrt (show 0 ≤ (i : ℝ) by positivity)
      dsimp only [A, B]
      linear_combination ha - hb
    have hsum : 0 < A + B := by positivity
    have he : 2 * D * (A - B) = (2 * D) / (A + B) := by
      apply (eq_div_iff hsum.ne').2
      rw [mul_assoc, hprod, mul_one]
    have hright : cappedModel z (((i : ℝ) + 1) / n) ≤ min (2 * D * (A - B)) z := by
      have hx : 0 < ((i : ℝ) + 1) / n := by positivity
      rw [cappedModel, ite_eq_right (not_le.2 hx), Real.sqrt_div (by positivity), he]
      change min (A / D)⁻¹ z ≤ _
      apply min_le_min_right
      rw [inv_div]
      exact (div_le_div_iff₀ hA hsum).2 (by nlinarith [mul_le_mul_of_nonneg_left hAB hD.le])
    have hleft : min (2 * D * (A - B)) z ≤ cappedModel z ((i : ℝ) / n) := by
      unfold cappedModel
      split_ifs with hzero
      · exact min_le_right _ _
      · rw [Real.sqrt_div (by positivity), he]
        change _ ≤ min (B / D)⁻¹ z
        have hi : 0 < (i : ℝ) := by
          exact (div_pos_iff_of_pos_right hn0).1 (lt_of_not_ge hzero)
        apply min_le_min_right
        rw [inv_div]
        exact (div_le_div_iff₀ hsum (Real.sqrt_pos.2 hi)).2
          (by nlinarith [mul_le_mul_of_nonneg_left hAB hD.le])
    exact ⟨pow_le_pow_left₀ (hnonneg _) hright k,
      pow_le_pow_left₀ ((hnonneg _).trans hright) hleft k⟩

/-- Finite error bound for the first moment at any fixed cap. -/
theorem discrete_capped_mean {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 1 ≤ z) :
    |(∑ i ∈ Finset.range n,
      min (2 * √(n : ℝ) * (√((i : ℝ) + 1) - √(i : ℝ))) z) / n -
      (2 - 1/z)| ≤ (z - 1) / n := by
  simpa only [pow_one, capped_mean hz] using discrete_capped_moment hn hz 1

/-- Finite error bound for the second moment at any fixed cap. -/
theorem discrete_capped_second_moment {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 1 ≤ z) :
    |(∑ i ∈ Finset.range n,
      (min (2 * √(n : ℝ) * (√((i : ℝ) + 1) - √(i : ℝ))) z)^2) / n -
      (1 + 2 * Real.log z)| ≤ (z^2 - 1) / n := by
  simpa only [capped_second_moment hz] using discrete_capped_moment hn hz 2

end PiMixedExponents

#print axioms PiMixedExponents.capped_mean
#print axioms PiMixedExponents.capped_second_moment
#print axioms PiMixedExponents.discrete_capped_moment
#print axioms PiMixedExponents.discrete_capped_mean
#print axioms PiMixedExponents.discrete_capped_second_moment
