module

public import LambertGap.UnequalSpecialization
public import LambertGap.IntegerSpecialization
public import LambertGap.UnequalCutoff

@[expose] public section

/-! The remaining analytic inputs in the specialization of the unequal shape. -/
namespace LambertGap.RootLocal

open Filter
open scoped Topology

private noncomputable def originRate : ℝ := 3070535 / 6
private def infinityRate : ℝ := 1709468
noncomputable def decayRate : ℝ := (1965199 / 3072000) * 160^3

/-- A rational upper target for the signed degree per cubic level. -/
noncomputable def signedDegreeUpperRate : ℝ :=
  6 * (259918 / 1000000) / Cutoff.piLower^2 * 160^3

/-- The nonzero real determinant and its upper logarithmic rate from the real axis estimate. -/
def UnequalRealAxisEstimate : Prop :=
  ∀ p : ℝ, 1 < p → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    unequalDeterminantValue n p (lambertValue p) ≠ 0 ∧
    Real.log |unequalDeterminantValue n p (lambertValue p)| ≤
      (-decayRate * Real.log p + ε) * (n : ℝ)^3

/-- The upper rate required of the totient-weighted signed allowance. -/
def UnequalSignedDegreeEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (unequalSignedDegree n : ℝ) ≤ (signedDegreeUpperRate + ε) * (n : ℝ)^3

private theorem eventually_normalization_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (originRate-ε) * (n : ℝ)^3 ≤ Origin.unequalNormalizationExponent n := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((89007/6 + 1)/ε)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn' : (M : ℝ) ≤ n := by exact_mod_cast hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnr : 89007/6 + 1 ≤ ε * (n : ℝ) := by
    have ht := (div_le_iff₀ hε).mp (hM.trans hn')
    linarith
  have hsq : (1 : ℝ) ≤ (n : ℝ)^2 := one_le_pow₀ hn1'
  have hN : 3070535 * (n : ℝ)^3 - 89007 * (n : ℝ)^2 <
      6 * (Origin.unequalNormalizationExponent n : ℝ) + 6 := by
    exact_mod_cast (Origin.unequalNormalizationExponent_bounds n).2
  unfold originRate
  nlinarith only [hN, hsq, mul_nonneg (sub_nonneg.mpr hnr) (sq_nonneg (n : ℝ))]

private theorem eventually_remainder_le (p d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (160*n : ℝ) * Real.log d +
        (1 - p⁻¹)⁻¹ ^ 2 * (155000 * (n : ℝ)^2 * (harmonic (174*n-1) : ℝ)) ≤ ε*(n : ℝ)^3 := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hscale := hcast.const_mul_atTop (show (0 : ℝ) < 174 by norm_num)
  have hlog : Tendsto (fun n : ℕ => Real.log (174*(n : ℝ))/(n : ℝ)) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop (1/174) 0 1 (by norm_num)).comp hscale
    convert ht using 1
    funext n
    rw [Function.comp_apply, pow_one, add_zero]
    ring
  have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  let C := (1 - p⁻¹)⁻¹ ^ 2 * 155000
  have ht : Tendsto (fun n : ℕ =>
      (160 * Real.log d) * (n : ℝ)⁻¹ ^ 2 + C * ((n : ℝ)⁻¹ + Real.log (174*n)/(n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      ((hi.pow 2).const_mul (160 * Real.log d)).add ((hi.add hlog).const_mul C)
  filter_upwards [ht.eventually_lt_const hε, eventually_ge_atTop (1 : ℕ)] with n hsmall hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hscale' : (0 : ℝ) < ((174*n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 174*n-1 by omega)
  have hH := harmonic_le_one_add_log (174*n-1)
  have hL : Real.log ((174*n-1 : ℕ) : ℝ) ≤ Real.log (174*(n : ℝ)) :=
    Real.log_le_log hscale' (by exact_mod_cast (Nat.sub_le (174*n) 1))
  have hHH : (harmonic (174*n-1) : ℝ) ≤ 1 + Real.log (174*(n : ℝ)) := by
    linarith only [hH, hL]
  have hsmall' := mul_lt_mul_of_pos_right hsmall (pow_pos hn0 3)
  have he : ((160 * Real.log d) * (n : ℝ)⁻¹ ^ 2 +
      C * ((n : ℝ)⁻¹ + Real.log (174*n)/(n : ℝ))) * (n : ℝ)^3 =
      (160*n : ℝ) * Real.log d + C * (n : ℝ)^2 * (1 + Real.log (174*n)) := by
    field_simp
  rw [he] at hsmall'
  exact (show (160*n : ℝ) * Real.log d +
        (1-p⁻¹)⁻¹^2 * (155000 * (n : ℝ)^2 * (harmonic (174*n-1) : ℝ)) ≤
      (160*n : ℝ) * Real.log d + C * (n : ℝ)^2 * (1 + Real.log (174*n)) by
    simpa only [C, mul_assoc] using add_le_add_right
      (mul_le_mul_of_nonneg_left hHH (show 0 ≤ C*(n : ℝ)^2 by positivity))
      (160*(n : ℝ)*Real.log d)).trans hsmall'.le

private theorem cutoff_gap {a b : ℕ} (hb : 0 < b) (hab : b < a) (hpow : b^406 < a^233) :
    0 < (originRate + decayRate - signedDegreeUpperRate) * Real.log (a : ℝ) -
        (infinityRate + decayRate) * Real.log (b : ℝ) := by
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hrat := logRatio_lt_of_pow_lt hb hab (by decide : 0 < 406) hpow
  have hmul := (div_lt_iff₀ (Real.log_pos ha)).mp hrat
  have hK : 0 < infinityRate + decayRate := by norm_num [infinityRate, decayRate]
  have hcoef : (infinityRate + decayRate) * (233/406) <
      originRate + decayRate - signedDegreeUpperRate := by
    norm_num [infinityRate, decayRate, originRate, signedDegreeUpperRate, Cutoff.piLower]
  have h1 := mul_lt_mul_of_pos_left hmul hK
  have h2 := mul_lt_mul_of_pos_right hcoef (Real.log_pos ha)
  linarith only [h1, h2]

/-- The paper's exact irrationality range follows from the signed degree
rate and the real determinant estimate. All normalization and specialization
arguments are included. -/
theorem irrationalityInWiderRange_of_estimates
    (hReal : UnequalRealAxisEstimate) (hDegree : UnequalSignedDegreeEstimate) :
    IrrationalityInWiderRange := by
  intro a b hb hab _ hpow
  let p : ℝ := (a : ℝ)/b
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb
  have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hp : 1 < p := (one_lt_div hb0).mpr (by exact_mod_cast hab)
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hlog : Real.log p + Real.log (b : ℝ) = Real.log (a : ℝ) := by
    change Real.log ((a : ℝ)/b) + Real.log (b : ℝ) = _
    rw [Real.log_div (zero_lt_one.trans ha).ne' hb0.ne', sub_add_cancel]
  let A := Real.log (a : ℝ)
  let B := Real.log (b : ℝ)
  let gap := (originRate + decayRate - signedDegreeUpperRate)*A -
    (infinityRate+decayRate)*B
  have hA : 0 < A := Real.log_pos ha
  have hgap : 0 < gap := cutoff_gap hb hab hpow
  let ε := gap / (4*(A+1))
  have hε : 0 < ε := div_pos hgap (by linarith)
  have hslack : 2*ε*(A+1) = gap/2 := by
    unfold ε
    field_simp
    ring
  apply irrational_of_specialized_polynomials hb
  intro y hy
  let d : ℤ := y.den
  let c := y.num
  have hd : d ≠ 0 := by
    change (y.den : ℤ) ≠ 0
    exact_mod_cast y.den_nz
  have hval : (c : ℝ)/(d : ℝ) = lambertValue p := (Rat.cast_def y).symm.trans hy
  classical
  let P : ℕ → Polynomial ℤ := fun n =>
    if hn : unequalDeterminantValue n p ((c : ℝ)/(d : ℝ)) ≠ 0 then
      (exists_unequal_polynomial_log_bound n c d hd hp hb1 hn).choose
    else 0
  refine ⟨P, ?_⟩
  filter_upwards [hReal p hp ε hε, hDegree ε hε, eventually_normalization_lower hε,
    eventually_remainder_le p (d : ℝ) hε, eventually_ge_atTop (1 : ℕ)] with n hr hD hN hE hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hrn, hrb⟩ := hr
  rw [← hval] at hrn hrb
  have hP := (exists_unequal_polynomial_log_bound n c d hd hp hb1 hrn).choose_spec
  simp only [P, dite_eq_left hrn]
  refine ⟨hP.1, hP.2.trans_lt ?_⟩
  rw [hlog]
  have hK : (3418936*(n : ℝ)^3 - 29669*(n : ℝ)^2 + 59*n)/2 ≤ infinityRate*(n : ℝ)^3 := by
    unfold infinityRate
    nlinarith only [mul_nonneg hn0.le (sub_nonneg.mpr hn1)]
  have hKB := mul_le_mul_of_nonneg_right hK (Real.log_nonneg hb1)
  have hDA := mul_le_mul_of_nonneg_right (sub_le_sub hD hN) hA.le
  have hpr : Real.log p = A-B := by
    change Real.log p = Real.log (a : ℝ) - Real.log (b : ℝ)
    linarith only [hlog]
  rw [hpr] at hrb
  have ht : (ε*(n : ℝ)^3) + infinityRate*(n : ℝ)^3*B +
      ((signedDegreeUpperRate+ε)*(n : ℝ)^3-(originRate-ε)*(n : ℝ)^3)*A +
      (-decayRate*(A-B)+ε)*(n : ℝ)^3 = (-gap + 2*ε*(A+1))*(n : ℝ)^3 := by
    unfold gap
    ring
  rw [hslack] at ht
  have hneg : (-gap + gap/2)*(n : ℝ)^3 < 0 :=
    mul_neg_of_neg_of_pos (by linarith only [hgap]) (pow_pos hn0 _)
  change _ * Real.log (d : ℝ) + _ + _ * A + _ + _ < 0
  nlinarith only [hKB, hDA, hrb, hE, ht, hneg]

end LambertGap.RootLocal
