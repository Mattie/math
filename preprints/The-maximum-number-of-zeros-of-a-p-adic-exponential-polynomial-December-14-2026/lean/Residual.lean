module

public import Moments
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
# Writing a functional as weighted Hasse derivatives

Multiplication by Bézout factors splits the functional into summands supported
at single residues. The binomial theorem computes each summand on monomials.
The argument applies over commutative rings with zero divisors.
-/

namespace Expo.Residual

open Polynomial Finset

variable {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A functional killed by a product of two coprime factors splits into
functionals killed by the individual factors. -/
private theorem split_functional (L : R[X] →ₗ[R] V) {A B : R[X]} (hc : IsCoprime A B)
    (ha : ∀ P : R[X], A * B ∣ P → L P = 0) :
    ∃ L₁ L₂ : R[X] →ₗ[R] V, (∀ P, L P = L₁ P + L₂ P) ∧
      (∀ P, A ∣ P → L₁ P = 0) ∧ (∀ P, B ∣ P → L₂ P = 0) := by
  obtain ⟨u, v, h⟩ := hc
  refine ⟨L.comp (LinearMap.mulLeft R (v * B)), L.comp (LinearMap.mulLeft R (u * A)),
    ?_, ?_, ?_⟩
  · intro P
    change L P = L (v * B * P) + L (u * A * P)
    rw [add_comm, ← map_add, ← add_mul, h, one_mul]
  · intro P hP
    change L (v * B * P) = 0
    apply ha
    rw [mul_comm (v * B)]
    exact mul_dvd_mul hP (dvd_mul_left _ _)
  · intro P hP
    change L (u * A * P) = 0
    exact ha _ (mul_dvd_mul (dvd_mul_left _ _) hP)

/-- Expand at a single residue using the binomial theorem. -/
private theorem centered_pow (a : R) (j : ℕ) :
    (X : R[X]) ^ j =
      ∑ h ∈ range (j + 1), ((j.choose h : R) * a ^ (j - h)) • (X - C a) ^ h := by
  calc
    (X : R[X]) ^ j = (X - C a + C a) ^ j := by rw [sub_add_cancel]
    _ = _ := by
      rw [add_pow]
      refine sum_congr rfl ?_
      intro h _
      rw [smul_eq_C_mul, C_mul, C_pow, map_natCast]
      ac_rfl

/-- A functional killed by `(X - C a)^m` uses only orders below `m`. -/
theorem local_monomial (L : R[X] →ₗ[R] V) (a : R) (m : ℕ)
    (ha : ∀ P : R[X], (X - C a) ^ m ∣ P → L P = 0) (j : ℕ) :
    L (X ^ j) =
      ∑ h ∈ range m, ((j.choose h : R) * a ^ (j - h)) • L ((X - C a) ^ h) := by
  rw [centered_pow a j, map_sum]
  simp_rw [map_smul]
  rcases le_total m (j + 1) with hm | hm
  · symm
    refine sum_subset (range_mono hm) ?_
    intro h _ hh
    rw [mem_range] at hh
    rw [ha _ (pow_dvd_pow _ (by omega)), smul_zero]
  · refine sum_subset (range_mono hm) ?_
    intro h _ hh
    rw [mem_range] at hh
    rw [Nat.choose_eq_zero_of_lt (show j < h by omega), Nat.cast_zero, zero_mul, zero_smul]

/-- Simultaneous Hasse weights for every monomial and a module-valued functional.
The differences of distinct residues are assumed to be units. -/
theorem exists_hasse_weights_module (L : R[X] →ₗ[R] V) (U : Finset ι) (x : ι → R)
    (m : ι → ℕ) (hu : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → IsUnit (x i - x j))
    (ha : ∀ P : R[X], (∏ i ∈ U, (X - C (x i)) ^ m i) ∣ P → L P = 0) :
    ∃ w : ℕ → ι → V, ∀ j : ℕ, L (X ^ j) = Expo.Moments.hasseRow U m x w j := by
  classical
  induction U using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨fun _ _ => 0, ?_⟩
    intro j
    rw [Expo.Moments.hasseRow, sum_empty]
    exact ha _ (by simp)
  | insert i U hi ih =>
    have hc : IsCoprime ((X - C (x i)) ^ m i) (∏ a ∈ U, (X - C (x a)) ^ m a) := by
      refine IsCoprime.prod_right ?_
      intro a ha'
      have hia : i ≠ a := fun e => hi (e.symm ▸ ha')
      exact (isCoprime_X_sub_C_of_isUnit_sub
        (hu i (mem_insert_self _ _) a (mem_insert_of_mem ha') hia)).pow
    simp only [prod_insert hi] at ha
    obtain ⟨L₁, L₂, he, h₁, h₂⟩ := split_functional L hc ha
    have hu' : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → IsUnit (x a - x b) :=
      fun a ha' b hb => hu a (mem_insert_of_mem ha') b (mem_insert_of_mem hb)
    obtain ⟨w, hw⟩ := ih L₂ hu' h₂
    refine ⟨fun h a => if a = i then L₁ ((X - C (x i)) ^ h) else w h a, ?_⟩
    intro j
    rw [he, local_monomial L₁ (x i) (m i) h₁, hw, Expo.Moments.hasseRow,
      Expo.Moments.hasseRow, sum_insert hi]
    simp only [ite_true]
    congr 1
    refine sum_congr rfl ?_
    intro a ha'
    have hai : a ≠ i := fun e => hi (e ▸ ha')
    simp only [ite_eq_right hai]

/-- Scalar version of the Hasse representation. -/
theorem exists_hasse_weights (L : R[X] →ₗ[R] R) (U : Finset ι) (x : ι → R) (m : ι → ℕ)
    (hu : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → IsUnit (x i - x j))
    (ha : ∀ P : R[X], (∏ i ∈ U, (X - C (x i)) ^ m i) ∣ P → L P = 0) :
    ∃ w : ℕ → ι → R, ∀ j : ℕ, L (X ^ j) = Expo.Moments.hasseRow U m x w j :=
  exists_hasse_weights_module L U x m hu ha

end Expo.Residual
