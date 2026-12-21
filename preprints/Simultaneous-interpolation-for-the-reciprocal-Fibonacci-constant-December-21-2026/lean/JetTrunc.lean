module

public import ThinJet
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {K : Type*} [Field K]

theorem trunc_rescale_poly (w : K⟦X⟧) (q : K) (J : ℕ) :
    PowerSeries.trunc J (((w.trunc J).comp (C q * X) : K[X]) : K⟦X⟧) =
      PowerSeries.trunc J (PowerSeries.rescale q w) := by
  ext i
  simp only [PowerSeries.coeff_trunc]
  split_ifs with hi
  · simp only [Polynomial.coeff_coe, comp_C_mul_X_coeff, PowerSeries.coeff_rescale,
      PowerSeries.coeff_trunc, ite_eq_left hi]
    exact mul_comm _ _
  · rfl

/-- A formal projective identity yields exactly the modular identity
used by the finite-dimensional endpoint argument. -/
theorem trunc_jetResidual_of_formal (q : K) (t₀₀ t₀₁ t₁₀ t₁₁ : K[X])
    (w : K⟦X⟧) (J : ℕ)
    (hw : (t₁₀ : K⟦X⟧) + (t₁₁ : K⟦X⟧)*w -
      ((t₀₀ : K⟦X⟧) + (t₀₁ : K⟦X⟧)*w) * PowerSeries.rescale q w = 0) :
    X^J ∣ jetResidual q t₀₀ t₀₁ t₁₀ t₁₁ (w.trunc J) := by
  let wp : K[X] := w.trunc J
  let zp : K[X] := wp.comp (C q * X)
  let v := PowerSeries.rescale q w
  have hz : PowerSeries.trunc J (zp : K⟦X⟧) = PowerSeries.trunc J v :=
    trunc_rescale_poly w q J
  have hfirst : PowerSeries.trunc J ((t₁₀ : K⟦X⟧) + (t₁₁ : K⟦X⟧)*(wp : K⟦X⟧)) =
      PowerSeries.trunc J ((t₁₀ : K⟦X⟧) + (t₁₁ : K⟦X⟧)*w) := by
    simp only [map_add, wp, PowerSeries.trunc_mul_trunc]
  have hsecond : PowerSeries.trunc J ((t₀₀ : K⟦X⟧) + (t₀₁ : K⟦X⟧)*(wp : K⟦X⟧)) =
      PowerSeries.trunc J ((t₀₀ : K⟦X⟧) + (t₀₁ : K⟦X⟧)*w) := by
    simp only [map_add, wp, PowerSeries.trunc_mul_trunc]
  have hprod : PowerSeries.trunc J (((t₀₀ : K⟦X⟧) + (t₀₁ : K⟦X⟧)*(wp : K⟦X⟧)) *
      (zp : K⟦X⟧)) = PowerSeries.trunc J (((t₀₀ : K⟦X⟧) + (t₀₁ : K⟦X⟧)*w) * v) := by
    rw [← PowerSeries.trunc_trunc_mul_trunc, hz, hsecond, PowerSeries.trunc_trunc_mul_trunc]
  let p := jetResidual q t₀₀ t₀₁ t₁₀ t₁₁ wp
  have ht : PowerSeries.trunc J (p : K⟦X⟧) = 0 := by
    have he : (p : K⟦X⟧) = ((t₁₀ : K⟦X⟧) + (t₁₁ : K⟦X⟧)*(wp : K⟦X⟧)) -
        ((t₀₀ : K⟦X⟧) + (t₀₁ : K⟦X⟧)*(wp : K⟦X⟧)) * (zp : K⟦X⟧) := by
      simp [p, jetResidual, zp]
    rw [he, PowerSeries.trunc_sub, hfirst, hprod, ← PowerSeries.trunc_sub, hw, map_zero]
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hcoeff := congrArg (fun f : K[X] => f.coeff i) ht
  simpa only [PowerSeries.coeff_trunc, ite_eq_left hi, Polynomial.coeff_coe, coeff_zero]
    using hcoeff

end Thin
