module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
Independent comparison statements. All six theorem bodies are placeholders.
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

namespace Expo.PadicDisk

theorem fixed_envelope (p : ℕ) [Fact p.Prime] (E : IntermediateField ℚ_[p] ℂ_[p])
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
        (∀ n : ℕ, 2 ≤ n → Z n < p ^ f * (n + e * Nat.clog p n - 1)) ∧
        Filter.limsup
          (fun n : ℕ => ((Z n : ℝ) / (p : ℝ) ^ f - (n : ℝ)) / Real.logb p n)
          Filter.atTop = (e : ℝ) := by
  sorry

end Expo.PadicDisk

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
