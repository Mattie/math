module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace Expo.PadicDisk

theorem third_term (p : ℕ) [Fact p.Prime] (E : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] E] :
    ∃ (e f : ℕ) (t u : ℂ_[p]),
      1 ≤ e ∧ 1 ≤ f ∧
      t ∈ E ∧ ‖t‖ < 1 ∧ ‖t‖ ^ e = ‖(p : ℂ_[p])‖ ∧
      (∀ y : ℂ_[p], y ∈ E → ‖y‖ < 1 → ‖y‖ ≤ ‖t‖) ∧
      (∀ y : ℂ_[p], y ∈ E → ‖y‖ ≤ 1 → ‖y ^ (p ^ f) - y‖ < 1) ∧
      u ∈ E ∧ ‖u‖ ≤ 1 ∧
      (∀ i < f - 1, ‖u ^ (p ^ (f - 1)) - u ^ (p ^ i)‖ = 1) ∧
      ∃ Z : ℕ → ℕ,
        (∀ n : ℕ, 2 ≤ n →
          IsGreatest
            {m : ℕ | ∃ (U : Finset ℕ) (b : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
              (∑ i ∈ U, b i) ≤ n ∧
              (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
              (∀ i ∈ U, x i ∈ E) ∧
              (let F := fun z : ℂ_[p] =>
                 ∑ i ∈ U, (∑ h ∈ Finset.range (b i), c h i * z ^ h) * NormedSpace.exp (x i * z)
               (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
               ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
                 (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
                   (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
                 (∑ z ∈ s, l z) = m)}
            (Z n)) ∧
        ∃ C : ℕ,
          (∀ n : ℕ, 2 ≤ n →
            (p - 1) * (Z n / (p ^ f)) +
              e * (sInf {i : ℕ | n ≤ (fun x : ℕ => p ^ x)^[i] 1}) ≤
            (p - 1) * (n + e * Nat.clog p n) + C) ∧
          (∀ N : ℕ, ∃ n : ℕ, 2 ≤ n ∧ N ≤ n ∧
            (p - 1) * (n + e * Nat.clog p n) ≤
            (p - 1) * (Z n / (p ^ f)) +
              e * (sInf {i : ℕ | n ≤ (fun x : ℕ => p ^ x)^[i] 1}) + C) := by
  sorry

end Expo.PadicDisk
