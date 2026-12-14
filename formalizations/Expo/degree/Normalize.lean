module

public import Recurrence
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Normalizing a recurrence over a valuation ring

The remainder of a monomial modulo the monic recurrence polynomial has
integral coefficients. The ultrametric inequality therefore bounds every
term by the maximum of the first terms. Dividing by a maximizing term
puts the sequence in the closed unit ball, with one initial entry equal to one.
-/

open Polynomial Finset

namespace Expo.Normalize

open Endpoint Recurrence

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Scaling all terms scales the associated linear functional. -/
theorem functional_scale (a : ℕ → R) (c : R) :
    functional (fun j => c * a j) = c • functional a := by
  apply equal_on_powers
  intro j
  rw [functional_pow, LinearMap.smul_apply, functional_pow, smul_eq_mul]

/-- Multiplication by a fixed scalar preserves the recurrence. -/
theorem recurs_scale {a : ℕ → R} {P : R[X]} (c : R) (h : Recurs (functional a) P) :
    Recurs (functional (fun j => c * a j)) P := by
  rw [functional_scale]
  intro Q hQ
  rw [LinearMap.smul_apply, h Q hQ, smul_zero]

/-- A recurrence descends along a ring embedding. -/
theorem recurs_of_map (ι : R →+* S) (hinj : Function.Injective ι) {a : ℕ → R}
    {P : R[X]} (h : Recurs (functional (ι ∘ a)) (P.map ι)) :
    Recurs (functional a) P := by
  intro Q hQ
  apply hinj
  rw [← functional_map, map_zero]
  exact h _ (Polynomial.map_dvd ι hQ)

variable {K : Type*} [NontriviallyNormedField K]

/-- Division by a fixed scalar preserves the recurrence. -/
theorem recurs_div {A : ℕ → K} {P : K[X]} (c : K) (h : Recurs (functional A) P) :
    Recurs (functional (fun j => A j / c)) P := by
  simpa only [div_eq_mul_inv, mul_comm] using recurs_scale c⁻¹ h

variable [IsUltrametricDist K] {n : ℕ}

/-- Any nonnegative bound on the first `n` terms propagates through a monic
recurrence of degree `n` whose coefficients lie in the closed unit ball. -/
theorem norm_le_of_initial (ι : R →+* K) (hint : ∀ a : R, ‖ι a‖ ≤ 1)
    (A : ℕ → K) (P : R[X]) (hm : P.Monic) (hd : P.natDegree = n)
    (hrec : Recurs (functional A) (P.map ι)) {D : ℝ} (hD : 0 ≤ D)
    (hinit : ∀ i < n, ‖A i‖ ≤ D) (j : ℕ) : ‖A j‖ ≤ D := by
  by_cases ho : P = 1
  · have hz := hrec (X ^ j) (by simp [ho])
    rw [functional_pow] at hz
    rwa [hz, norm_zero]
  let Q := (X : R[X]) ^ j %ₘ P
  have hQ : (Q.map ι).natDegree < n := by
    rw [← hd]
    exact lt_of_le_of_lt natDegree_map_le (natDegree_modByMonic_lt _ hm ho)
  have he : functional A (Q.map ι) = A j := by
    have h := hrec _ (Polynomial.map_dvd ι (dvd_modByMonic_sub (X ^ j) P))
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_sub, functional_pow,
      sub_eq_zero] at h
    exact h
  rw [← he, apply_eq_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hD
  intro i hi
  rw [mem_range] at hi
  rw [coeff_map, functional_pow, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hint _)).trans (hinit i (by omega))

/-- For a nonzero recurrence, the global maximum of the term norms occurs
among the first `n` entries and is positive. -/
theorem exists_initial_max (ι : R →+* K) (hint : ∀ a : R, ‖ι a‖ ≤ 1)
    (A : ℕ → K) (hne : ∃ j, A j ≠ 0) (P : R[X]) (hm : P.Monic) (hd : P.natDegree = n)
    (hrec : Recurs (functional A) (P.map ι)) :
    ∃ k < n, A k ≠ 0 ∧ ∀ j, ‖A j‖ ≤ ‖A k‖ := by
  obtain ⟨j, hj⟩ := hne
  have hn : 0 < n := by
    by_contra hz
    exact (norm_pos_iff.mpr hj).not_ge
      (norm_le_of_initial ι hint A P hm hd hrec le_rfl (by intro i hi; omega) j)
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range n) (fun i => ‖A i‖) ⟨0, mem_range.mpr hn⟩
  have hbound := norm_le_of_initial ι hint A P hm hd hrec (norm_nonneg (A k))
    (fun i hi => hmax i (mem_range.mpr hi))
  exact ⟨k, mem_range.mp hk, norm_pos_iff.mp ((norm_pos_iff.mpr hj).trans_le (hbound j)), hbound⟩

/-- Scale a nonzero recurrence into the ring representing the closed unit ball.
The same monic polynomial annihilates the integral sequence. -/
theorem exists_normalized (ι : R →+* K) (hinj : Function.Injective ι)
    (hball : ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ a : R, ι a = x)
    (A : ℕ → K) (hne : ∃ j, A j ≠ 0) (P : R[X]) (hm : P.Monic) (hd : P.natDegree = n)
    (hrec : Recurs (functional A) (P.map ι)) :
    ∃ (c : K) (B : ℕ → R), c ≠ 0 ∧ (∀ j, A j = c * ι (B j)) ∧
      (∃ j < n, ‖ι (B j)‖ = 1) ∧ Recurs (functional B) P := by
  have hint : ∀ a : R, ‖ι a‖ ≤ 1 := fun a => (hball _).mpr ⟨a, rfl⟩
  obtain ⟨k, hk, hc, hbound⟩ := exists_initial_max ι hint A hne P hm hd hrec
  have hlift : ∀ j, ∃ b : R, ι b = A j / A k := by
    intro j
    apply (hball _).mp
    rw [norm_div, div_le_one (norm_pos_iff.mpr hc)]
    exact hbound j
  choose B hB using hlift
  refine ⟨A k, B, hc, ?_, ⟨k, hk, ?_⟩, ?_⟩
  · intro j
    rw [hB, mul_div_cancel₀ _ hc]
  · rw [hB, div_self hc, norm_one]
  · apply recurs_of_map ι hinj
    rw [show ι ∘ B = fun j => A j / A k from funext hB]
    exact recurs_div _ hrec

end Expo.Normalize
