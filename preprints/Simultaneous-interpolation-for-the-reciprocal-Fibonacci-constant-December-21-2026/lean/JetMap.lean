module

public import JetNormalize

@[expose] public section

open Polynomial
open scoped PowerSeries BigOperators

namespace Thin

variable {K L : Type*} [Field K] [Field L]

theorem jetLift_map (σ : K →+* L) (q : K) (a b c : K⟦X⟧) (n : ℕ) :
    (σ ((jetLift q a b c n).1), σ ((jetLift q a b c n).2)) =
      jetLift (σ q) (PowerSeries.map σ a) (PowerSeries.map σ b) (PowerSeries.map σ c) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp
    · have h₁ (i : Fin n) : σ (jetLift q a b c i).1 =
          (jetLift (σ q) (PowerSeries.map σ a) (PowerSeries.map σ b) (PowerSeries.map σ c) i).1 :=
        congrArg Prod.fst (ih i i.isLt)
      have h₂ (i : Fin n) : σ (jetLift q a b c i).2 =
          (jetLift (σ q) (PowerSeries.map σ a) (PowerSeries.map σ b) (PowerSeries.map σ c) i).2 :=
        congrArg Prod.snd (ih i i.isLt)
      rw [jetLift_step q a b c hn, jetLift_step (σ q) _ _ _ hn]
      simp only [map_add, map_sum, map_mul, map_pow, map_div₀, map_neg,
        map_sub, map_one, PowerSeries.coeff_map, h₁, h₂]

theorem jetNumerator_map (σ : K →+* L) (q : K) (a b c : K⟦X⟧) :
    PowerSeries.map σ (jetNumerator q a b c) =
      jetNumerator (σ q) (PowerSeries.map σ a) (PowerSeries.map σ b) (PowerSeries.map σ c) := by
  apply PowerSeries.ext
  intro n
  simpa only [PowerSeries.coeff_map, jetNumerator, PowerSeries.coeff_mk] using
    congrArg Prod.fst (jetLift_map σ q a b c n)

theorem jetDenominator_map (σ : K →+* L) (q : K) (a b c : K⟦X⟧) :
    PowerSeries.map σ (jetDenominator q a b c) =
      jetDenominator (σ q) (PowerSeries.map σ a) (PowerSeries.map σ b) (PowerSeries.map σ c) := by
  apply PowerSeries.ext
  intro n
  simpa only [PowerSeries.coeff_map, jetDenominator, PowerSeries.coeff_mk] using
    congrArg Prod.snd (jetLift_map σ q a b c n)

theorem jet_map_inv (σ : K →+* L) {p : K⟦X⟧} (hp : PowerSeries.constantCoeff p ≠ 0) :
    PowerSeries.map σ p⁻¹ = (PowerSeries.map σ p)⁻¹ := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.map σ p) ≠ 0 := by
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    exact (map_ne_zero σ).mpr (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
  have ht := PowerSeries.mul_inv_cancel _ h0
  have hu : PowerSeries.map σ p⁻¹ * PowerSeries.map σ p = 1 := by
    rw [← map_mul, PowerSeries.inv_mul_cancel _ hp, map_one]
  calc
    _ = PowerSeries.map σ p⁻¹ * (PowerSeries.map σ p * (PowerSeries.map σ p)⁻¹) :=
      by rw [ht, mul_one]
    _ = _ := by rw [← mul_assoc, hu, one_mul]

theorem jetSlope_map (σ : K →+* L) (q : K) (a b c : K⟦X⟧) :
    PowerSeries.map σ (jetSlope q a b c) =
      jetSlope (σ q) (PowerSeries.map σ a) (PowerSeries.map σ b) (PowerSeries.map σ c) := by
  rw [jetSlope, map_mul, jetNumerator_map, jet_map_inv σ (by simp), jetDenominator_map, jetSlope]

theorem jet_map_polynomial (σ : K →+* L) (p : K[X]) :
    PowerSeries.map σ (p : K⟦X⟧) = ((p.map σ : L[X]) : L⟦X⟧) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map]

theorem transferSlope_map (σ : K →+* L) (q : K) (t₀₀ t₀₁ t₁₀ t₁₁ : K[X])
    (ht : t₁₁.coeff 0 ≠ 0) :
    PowerSeries.map σ (transferSlope q t₀₀ t₀₁ t₁₀ t₁₁) =
      transferSlope (σ q) (t₀₀.map σ) (t₀₁.map σ) (t₁₀.map σ) (t₁₁.map σ) := by
  unfold transferSlope
  rw [jetSlope_map]
  have ht0 : PowerSeries.constantCoeff (t₁₁ : K⟦X⟧) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  simp only [transferSeriesA, transferSeriesB, transferSeriesC, map_mul, map_neg, map_pow,
    jet_map_inv σ ht0, jet_map_polynomial, Polynomial.map_mul, Polynomial.map_sub]

end Thin
