module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Order.LiminfLimsup
public import FieldIndex
public import FieldResidue
public import FieldLimsup
public import FieldBound

@[expose] public section

/-! # The sharp upper envelope in a fixed finite extension

The parameters are recognized by the least positive valuation and the
least positive power of Frobenius which fixes every residue.
-/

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
  have hp : p.Prime := Fact.out
  obtain ⟨e,t,he,ht,ht1,htp,hmax⟩ := Envelope.ramification p E
  obtain ⟨f,u,hf,hres,hu,hi,horb⟩ := Envelope.residue p E
  let Z (n : ℕ) := sSup (counts ℂ_[p] (radius p) n (fun x => x ∈ E))
  have hupper (n : ℕ) (hn : 2 ≤ n) :
      Z n < p ^ f * (n + e * Nat.clog p n - 1) :=
    Envelope.upper E hn he hf t ht1 htp hmax hres (Envelope.maximum E hn).1
  refine ⟨e,f,t,u,he,hf,ht,ht1,htp,hmax,hres,hu,hi,horb,Z,?_,hupper,?_⟩
  · intro n hn
    have h := Envelope.maximum E hn
    change IsGreatest (counts ℂ_[p] (radius p) n (fun x => x ∈ E)) (Z n) at h
    rw [counts_eq] at h
    exact h
  · apply Envelope.sharp hp he hf Z hupper
    intro a b hba hb
    have lo := Envelope.lower E hf t u ht ht1 htp he hu hi horb a b hba hb
    exact (Envelope.maximum E (n := p ^ a - e * (a-b-2) + f + 1) (by omega)).2 lo

end Expo.PadicDisk
