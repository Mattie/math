module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Padics.Complex

@[expose] public section

namespace Expo.PadicDisk

theorem minimum_degree (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    IsLeast
      {d : ℕ | ∃ (E : IntermediateField ℚ_[p] ℂ_[p]) (_ : FiniteDimensional ℚ_[p] E),
        Module.finrank ℚ_[p] E = d ∧
        ∃ (U : Finset ℕ) (b : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
          (∑ i ∈ U, b i) ≤ n ∧
          (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
          (∀ i ∈ U, x i ∈ E) ∧
          (let F := fun z : ℂ_[p] =>
             ∑ i ∈ U, (∑ h ∈ Finset.range (b i), c h i * z ^ h) * NormedSpace.exp (x i * z)
           (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
           ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
             (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
               (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
             (∑ z ∈ s, l z) = p ^ (n - 2))}
      (max 1 (n - (if p = 2 then 3 else 2))) := by
  sorry

end Expo.PadicDisk
