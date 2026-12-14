module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers

@[expose] public section

/-!
Independent comparison statements. The three theorem bodies are placeholders.
The finite weights count geometric zeros with analytic multiplicity in the open
disk. Each degree budget counts the available ordinary polynomial coefficients.
-/

namespace Expo.PadicDisk

theorem split_maximum (p : ℕ) [Fact p.Prime] {n b : ℕ} (hn : n ≤ p) (hb : 1 ≤ b)
    (hlo : (b + 1) * (b + 2) / 2 ≤ n) (hhi : n < (b + 2) * (b + 3) / 2) :
    IsGreatest
      {m : ℕ | ∃ (U : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
        (∑ i ∈ U, d i) ≤ n ∧
        (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
        (∀ i ∈ U, ∃ a : ℤ_[p], algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) = x i) ∧
        (let F := fun z : ℂ_[p] =>
           ∑ i ∈ U, (∑ h ∈ Finset.range (d i), c h i * z ^ h) * NormedSpace.exp (x i * z)
         (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
         ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
           (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
             (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
           (∑ z ∈ s, l z) = m)}
      (b * p + if n + 1 = (b + 2) * (b + 3) / 2 then 1 else 0) := by
  sorry

theorem split_two (p : ℕ) [Fact p.Prime] :
    IsGreatest
      {m : ℕ | ∃ (U : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
        (∑ i ∈ U, d i) ≤ 2 ∧
        (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
        (∀ i ∈ U, ∃ a : ℤ_[p], algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) = x i) ∧
        (let F := fun z : ℂ_[p] =>
           ∑ i ∈ U, (∑ h ∈ Finset.range (d i), c h i * z ^ h) * NormedSpace.exp (x i * z)
         (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
         ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
           (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
             (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
           (∑ z ∈ s, l z) = m)}
      1 := by
  sorry

theorem unrestricted_maximum (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest
      {m : ℕ | ∃ (U : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → ℂ_[p]) (c : ℕ → ℕ → ℂ_[p]),
        (∑ i ∈ U, d i) ≤ n ∧
        (∀ i ∈ U, ‖x i‖ ≤ 1) ∧
        (let F := fun z : ℂ_[p] =>
           ∑ i ∈ U, (∑ h ∈ Finset.range (d i), c h i * z ^ h) * NormedSpace.exp (x i * z)
         (∃ z : ℂ_[p], ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧ F z ≠ 0) ∧
         ∃ (s : Finset ℂ_[p]) (l : ℂ_[p] → ℕ),
           (∀ z ∈ s, ‖z‖ < ((p : ℝ)⁻¹) ^ (((p - 1 : ℕ) : ℝ)⁻¹) ∧
             (l z : ℕ∞) ≤ analyticOrderAt F z) ∧
           (∑ z ∈ s, l z) = m)}
      (p ^ (n - 2)) := by
  sorry

end Expo.PadicDisk
