module

public import Endpoint
public import Moments
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

/-!
# Recurrences, reduction, and the coefficients of exponential polynomials

The derivative sequence of a polynomial times an exponential is the sequence
of weighted Taylor coefficients of the monomials at its frequency.  This
description works over an arbitrary commutative ring and permits coincident
frequencies.  Every finite sum gives a linear recurrence.
-/

open Polynomial Finset

namespace Expo.Recurrence

noncomputable section

variable {ι R S : Type*} [CommRing R] [CommRing S]

def functional (a : ℕ → R) : R[X] →ₗ[R] R :=
  (basisMonomials R).constr R a

@[simp] theorem functional_pow (a : ℕ → R) (i : ℕ) :
    functional a (X ^ i) = a i := by
  have h := (basisMonomials R).constr_basis R a i
  simp only [coe_basisMonomials, monomial_one_right_eq_X_pow] at h
  exact h

theorem equal_on_powers {L M : R[X] →ₗ[R] R} (he : ∀ j : ℕ, L (X ^ j) = M (X ^ j)) :
    L = M := by
  apply LinearMap.ext
  intro P
  rw [Endpoint.apply_eq_sum, Endpoint.apply_eq_sum M]
  exact sum_congr rfl fun i _ => by rw [he]

theorem functional_map (φ : R →+* S) (a : ℕ → R) (P : R[X]) :
    functional (φ ∘ a) (P.map φ) = φ (functional a P) := by
  conv => lhs; rw [P.as_sum_range_C_mul_X_pow]
  rw [Endpoint.apply_eq_sum (functional a), map_sum, Polynomial.map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, ← smul_eq_C_mul,
    map_smul, smul_eq_mul, functional_pow, Function.comp_apply, map_mul, functional_pow]

theorem recurs_map {a : ℕ → R} {P : R[X]} (φ : R →+* S)
    (h : Endpoint.Recurs (functional a) P) :
    Endpoint.Recurs (functional (φ ∘ a)) (P.map φ) := by
  rw [Endpoint.recurs_iff] at h ⊢
  intro i
  have hh := functional_map φ a (P * X ^ i)
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X, h, map_zero] at hh
  exact hh

/-- A single Hasse derivative at a. -/
def jet (a : R) (h : ℕ) : R[X] →ₗ[R] R :=
  (lcoeff R h).comp (taylor a)

theorem jet_pow (a : R) (h j : ℕ) :
    jet a h (X ^ j) = (j.choose h : R) * a ^ (j - h) := by
  change (taylor a (X ^ j)).coeff h = _
  rw [taylor_coeff, ← monomial_one_right_eq_X_pow, hasseDeriv_monomial, eval_monomial, mul_one]

theorem jet_vanish {a : R} {h d : ℕ} (hh : h < d) {P : R[X]}
    (ha : (X - C a) ^ d ∣ P) : jet a h P = 0 := by
  change (taylor a P).coeff h = 0
  obtain ⟨Q, rfl⟩ := ha
  rw [taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  exact (X_pow_dvd_iff.mp (dvd_mul_right _ _)) h hh

set_option maxHeartbeats 600000 in
/-- The characteristic polynomial is the product of all local factors. -/
theorem hasse_recurs (U : Finset ι) (d : ι → ℕ) (x : ι → R) (w : ℕ → ι → R) :
    Endpoint.Recurs (functional (Moments.hasseRow U d x w))
      (∏ i ∈ U, (X - C (x i)) ^ d i) := by
  have he : functional (Moments.hasseRow U d x w) =
      ∑ i ∈ U, ∑ h ∈ range (d i), (w h i) • jet (x i) h := by
    apply equal_on_powers
    intro j
    simp only [functional_pow, Moments.hasseRow, LinearMap.sum_apply, LinearMap.smul_apply,
      jet_pow, smul_eq_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun h _ => ?_
    exact mul_comm _ _
  rw [he]
  intro P hP
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  refine sum_eq_zero fun i hi => sum_eq_zero fun h hh => ?_
  have hd : (X - C (x i)) ^ d i ∣ P :=
    dvd_trans (dvd_prod_of_mem (fun t => (X - C (x t)) ^ d t) hi) hP
  rw [jet_vanish (mem_range.mp hh) hd, smul_zero]

/-- A list of roots, counted with every repetition. -/
def roots (U : Finset ι) (d : ι → ℕ) (x : ι → R) : List R :=
  U.toList.flatMap fun i => List.replicate (d i) (x i)

omit [CommRing R] in
theorem roots_length (U : Finset ι) (d : ι → ℕ) (x : ι → R) :
    (roots U d x).length = ∑ i ∈ U, d i := by
  simp [roots, List.length_flatMap]

theorem roots_prod (U : Finset ι) (d : ι → ℕ) (x : ι → R) :
    ((roots U d x).map (fun a => X - C a)).prod = ∏ i ∈ U, (X - C (x i)) ^ d i := by
  rw [roots, ← Finset.prod_map_toList]
  generalize U.toList = l
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.flatMap_cons, List.map_append, List.prod_append, ih,
      List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate]

theorem recurs_list (U : Finset ι) (d : ι → ℕ) (x : ι → R) (w : ℕ → ι → R) :
    Endpoint.Recurs (functional (Moments.hasseRow U d x w))
      ((roots U d x).map (fun a => X - C a)).prod := by
  rw [roots_prod]
  exact hasse_recurs U d x w

end
end Expo.Recurrence
