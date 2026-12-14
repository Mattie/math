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
public import ThirdUpper
public import ThirdExample
public import ThinTower

@[expose] public section

/-!
# Sharp third term for zero counts over a fixed local field

The forward inequality holds at every order at least two. The reverse
inequality, with the same error constant, holds at arbitrarily large orders.
The height is the first power-tower index reaching the given order.
-/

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
  have hp : p.Prime := Fact.out
  obtain ⟨e,t,he,ht,ht1,htp,hmax⟩ := Envelope.ramification p E
  obtain ⟨f,u,hf,hres,hu,hi,horb⟩ := Envelope.residue p E
  let Z (n : ℕ) := sSup (counts ℂ_[p] (radius p) n (fun x => x ∈ E))
  obtain ⟨D,hD⟩ := Third.upper E he hf t ht ht1 htp hmax hres
  obtain ⟨C,hC⟩ := Third.thin_tower hp he hf
  refine ⟨e,f,t,u,he,hf,ht,ht1,htp,hmax,hres,hu,hi,horb,Z,?_,C+D,?_,?_⟩
  · intro n hn
    have h := Envelope.maximum E hn
    change IsGreatest (counts ℂ_[p] (radius p) n (fun x => x ∈ E)) (Z n) at h
    rw [counts_eq] at h
    exact h
  · intro n hn
    exact (hD n (Z n) hn (Envelope.maximum E hn)).trans
      (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  · intro N
    obtain ⟨a,k,hk,hn,hN,hs,hthin⟩ := hC N
    let n := p ^ a - k + f + 1
    have hex := Third.example_lower E hf t u ht ht1 htp he hu hi horb a k hk hs
    have hZ : p ^ (a+f) ≤ Z n := (Envelope.maximum E hn).2 hex
    have hdiv : p ^ a ≤ Z n / p ^ f := by
      rw [Nat.le_div_iff_mul_le (pow_pos hp.pos f), ← pow_add]
      exact hZ
    refine ⟨n,hn,hN,hthin.trans ?_⟩
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hdiv) _)
      (Nat.le_add_right _ _)

end Expo.PadicDisk
