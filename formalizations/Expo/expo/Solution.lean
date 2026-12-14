module

public import Ordinary

@[expose] public section

/-!
# Sharp zero counts on the open exponential disk

The statements use only Mathlib objects. In particular the order of vanishing
is analyticOrderAt, the coefficients are ordinary polynomial coefficients,
and the split condition uses the inclusion of the p-adic integers.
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
  have h := exact_split p hn hb hlo hhi
  rw [counts_eq] at h
  exact h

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
  have h := counts_split_two p
  rw [counts_eq] at h
  exact h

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
  have h := exact_unrestricted p hn
  rw [counts_eq] at h
  simp only [ordinary,implies_true,true_and] at h
  exact h

end Expo.PadicDisk
