module

public import JetLinear
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open scoped PowerSeries BigOperators

namespace Thin

variable {K : Type*} [Field K]

noncomputable def jetSlope (q : K) (a b c : K⟦X⟧) : K⟦X⟧ :=
  jetNumerator q a b c * (jetDenominator q a b c)⁻¹

@[simp] theorem jetSlope_const (q : K) (a b c : K⟦X⟧) :
    PowerSeries.constantCoeff (jetSlope q a b c) = 0 := by
  rw [jetSlope, map_mul, jetNumerator_const, zero_mul]

theorem jetSlope_mul (q : K) (a b c : K⟦X⟧) :
    jetSlope q a b c * jetDenominator q a b c = jetNumerator q a b c := by
  rw [jetSlope, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

/-- The lifted coefficients satisfy the projective recursion without
division. In particular the recurrence transfers to finite Taylor jets. -/
theorem jetSlope_recurrence (q : K) (a b c : K⟦X⟧)
    (hq : ∀ n : ℕ, 0 < n → q^n ≠ 1)
    (ha : PowerSeries.constantCoeff a = 0)
    (hb : PowerSeries.constantCoeff b = 0)
    (hc : PowerSeries.constantCoeff c = 0) :
    let w := jetSlope q a b c
    (w-a) * (1-c*PowerSeries.rescale q w) = b*PowerSeries.rescale q w := by
  let w := jetSlope q a b c
  let F := jetNumerator q a b c
  let G := jetDenominator q a b c
  let ρ := PowerSeries.rescale q
  have hmul : w*G = F := jetSlope_mul q a b c
  have hG : G = (1-c*ρ w)*ρ G := by
    have h : G = ρ G - c*ρ F := jetDenominator_eq q a b c hq hc
    rw [← hmul, map_mul] at h
    linear_combination h
  have hF : w*G = a*G + b*(ρ w*ρ G) := by
    have h : F = a*G + b*ρ F := jetNumerator_eq q a b c ha hb
    rw [← hmul, map_mul] at h
    exact h
  have hρG : ρ G ≠ 0 := by
    intro hz
    have h := congrArg (PowerSeries.coeff 0) hz
    change PowerSeries.coeff 0 (PowerSeries.rescale q G) = PowerSeries.coeff 0 0 at h
    simp only [PowerSeries.coeff_rescale, pow_zero, one_mul, map_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, G, jetDenominator_const, one_ne_zero] at h
  change (w-a) * (1-c*ρ w) = b*ρ w
  apply mul_right_cancel₀ hρG
  conv at hF => lhs; rw [hG]
  conv at hF => rhs; lhs; rw [hG]
  linear_combination hF

end Thin
