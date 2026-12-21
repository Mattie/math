module

public import ThinDivisors

@[expose] public section

open Polynomial

namespace Thin

variable {K : Type*} [Field K]

/-- Coordinate form of the local transfer identity, reduced modulo `G`.
The right column has first coordinate one after the argument shift. -/
theorem dvd_shifted_rowDet {G w z s t₀₀ t₀₁ t₁₀ t₁₁ : K[X]}
    {A B : K[X] × K[X]}
    (hA : G ∣ contract A 1 w) (hB : G ∣ contract B 1 z)
    (h₀ : G ∣ t₀₀ + t₀₁ * w - s)
    (h₁ : G ∣ t₁₀ + t₁₁ * w - s * z) :
    G ∣ rowDet A (B.1 * t₀₀ + B.2 * t₁₀, B.1 * t₀₁ + B.2 * t₁₁) := by
  have h := dvd_add (hB.mul_left s) (dvd_add (h₀.mul_left B.1) (h₁.mul_left B.2))
  have hcontract :
      G ∣ contract (B.1 * t₀₀ + B.2 * t₁₀, B.1 * t₀₁ + B.2 * t₁₁) 1 w := by
    convert h using 1
    unfold contract
    ring
  exact dvd_rowDet_of_primitive ⟨1, 0, by simp⟩ hA hcontract

theorem X_pow_dvd_scaled_contract {J : ℕ} {w : K[X]} {A : K[X] × K[X]} (c : K)
    (h : X ^ J ∣ contract A 1 w) :
    X ^ J ∣ contract (A.1.comp (C c * X), A.2.comp (C c * X)) 1 (w.comp (C c * X)) := by
  have hmap := map_dvd (compRingHom (C c * X)) h
  simp only [map_pow, coe_compRingHom_apply, X_comp, mul_pow] at hmap
  have hd : X ^ J ∣ (contract A 1 w).comp (C c * X) :=
    (dvd_mul_left _ _).trans hmap
  simpa only [contract, add_comp, mul_comp, one_comp] using hd

end Thin
