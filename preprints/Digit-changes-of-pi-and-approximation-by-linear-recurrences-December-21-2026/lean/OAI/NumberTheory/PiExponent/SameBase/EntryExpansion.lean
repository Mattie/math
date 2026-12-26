import OAI.NumberTheory.PiExponent.Approximation.MatrixArithmetic

/-!
# Row expansion of a cleared matrix entry into pure functionals

This file is Steps 1 to 3 of Lemma C in `HANDOFF.md`.

After clearing denominators, an entry of OpenAI's interpolation matrix in row `(j, s, β)` and
column `(h, α)` is a sum over `σ ≤ s` and index shifts `k` of

  `(∏ i, q i ^ k i) * (integer scalar depending only on the row and (σ, k)) *
     pureEntry p j σ (β + k) h α`,

where the pure functional `pureEntry` depends on the row only through the label `(j, σ, β + k)`.
The power of the denominators `q i` attached to each term is what Lemma C exploits.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

open scoped BigOperators
open Polynomial

/-- Binomial expansion of `(a + c * G) ^ d`, with the summation range extended to any `e ≥ d`. -/
theorem shifted_pow_expansion (a c : ℂ) (G : ℂ[X]) (d e : ℕ) (hde : d ≤ e) :
    (C a + C c * G) ^ d =
      ∑ k : Fin (e + 1), C ((d.choose k : ℂ) * a ^ (d - k) * c ^ (k : ℕ)) * G ^ (k : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k => C ((d.choose k : ℂ) * a ^ (d - k) * c ^ k) * G ^ k) (e + 1), add_comm, add_pow]
  have hsub : Finset.range (d + 1) ⊆ Finset.range (e + 1) :=
    Finset.range_subset_range.mpr (by omega)
  refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
  · apply Finset.sum_congr rfl
    intro k _
    simp only [mul_pow, map_mul, map_pow, map_natCast]
    ring
  · intro k _ hk
    have hlt : d < k := by
      simpa [Finset.mem_range] using hk
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Coefficients of `(1 + X) ^ h * P`. -/
theorem coeff_one_add_X_pow_mul (h s : ℕ) (P : ℂ[X]) :
    ((1 + X) ^ h * P).coeff s = ∑ σ : Fin (s + 1), (h.choose σ : ℂ) * P.coeff (s - σ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun σ => (h.choose σ : ℂ) * P.coeff (s - σ)) (s + 1)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [coeff_one_add_X_pow]

/-- The binomial identity behind the change of index `β ↦ β + k`. -/
theorem choose_mul_choose_sub (α β k : ℕ) :
    α.choose β * (α - β).choose k = α.choose (β + k) * (β + k).choose k := by
  have h := Nat.choose_mul (n := α) (k := β + k) (s := β) (Nat.le_add_right β k)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at h
  exact h.symm

variable {m : ℕ}

/-- The pure functional with label `(j, σ, b)`, evaluated at the column `(h, α)`. It is a
Gaussian integer and depends on the approximations only through the numerators `p`. -/
noncomputable def pureEntry (p : Fin m → ℤ) (j σ : ℕ) (b : Fin m → ℕ)
    (h : ℕ) (α : Fin m → ℕ) : GaussianInt :=
  (h.choose σ : GaussianInt) * (∏ i, ((α i).choose (b i) : GaussianInt)) *
    ∏ i, (⟨0, 2 * (j : ℤ) * p i⟩ : GaussianInt) ^ (α i - b i)

theorem pureEntry_cast (p : Fin m → ℤ) (j σ : ℕ) (b : Fin m → ℕ) (h : ℕ) (α : Fin m → ℕ) :
    ((pureEntry p j σ b h α : GaussianInt) : ℂ) =
      (h.choose σ : ℂ) * (∏ i, ((α i).choose (b i) : ℂ)) *
        ∏ i, ((j : ℂ) * (2 * Complex.I * (p i : ℂ))) ^ (α i - b i) := by
  simp only [pureEntry, map_mul, map_prod, map_pow, map_natCast,
    InterpolationMatrix.gaussian_center_cast]

/-- The scalar attached to the choice `(σ, k)` in row `(s, β)`: clearing factor times binomials
times a coefficient of a product of truncated logarithms. -/
noncomputable def expansionScalar (T e : Fin m → ℕ) (s : ℕ) (β : Fin m → ℕ)
    (σ : ℕ) (k : Fin m → ℕ) : ℂ :=
  (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) * (∏ i, ((β i + k i).choose (k i) : ℂ)) *
    (∏ i, InterpolationMatrix.truncatedLog (T i) ^ k i).coeff (s - σ)

/-- The scalar is a Gaussian integer (in fact a rational integer) once `k ≤ e`. -/
theorem expansionScalar_mem (T e : Fin m → ℕ) (s : ℕ) (β : Fin m → ℕ) (σ : ℕ)
    (k : Fin m → ℕ) (hk : ∀ i, k i ≤ e i) :
    expansionScalar T e s β σ k ∈ GaussianInt.toComplex.range := by
  have hcoeff := Arithmetic.common_denominator_coeff_gaussian Finset.univ
    (fun i => Nat.lcmUpto (T i)) e k (fun i => InterpolationMatrix.truncatedLog (T i)) 1
    (fun i _ => hk i) (fun i _ => Arithmetic.cleared_log_trunc_mem (T i)) (s - σ)
  rw [Polynomial.map_one, one_mul] at hcoeff
  have hchoose : (∏ i, ((β i + k i).choose (k i) : ℂ)) ∈ GaussianInt.toComplex.range := by
    apply GaussianInt.toComplex.range.prod_mem
    intro i _
    exact ⟨((β i + k i).choose (k i) : GaussianInt), by simp⟩
  have hmul := GaussianInt.toComplex.range.mul_mem hchoose hcoeff
  convert hmul using 1
  unfold expansionScalar
  ring

/-- Expansion of a coefficient of `(1 + X) ^ h * ∏ i, (a i + c i * G i) ^ d i` over `σ ≤ s` and
index shifts `k ≤ e`, for any `e ≥ d`. -/
theorem coeff_product_expansion (a c : Fin m → ℂ) (G : Fin m → ℂ[X]) (d e : Fin m → ℕ)
    (hde : ∀ i, d i ≤ e i) (h s : ℕ) :
    ((1 + X) ^ h * ∏ i, (C (a i) + C (c i) * G i) ^ d i).coeff s =
      ∑ σ : Fin (s + 1), ∑ k : (∀ i, Fin (e i + 1)),
        (∏ i, (((d i).choose (k i) : ℂ) * a i ^ (d i - k i) * c i ^ (k i : ℕ))) *
          ((h.choose σ : ℂ) * (∏ i, G i ^ (k i : ℕ)).coeff (s - σ)) := by
  classical
  have hprod : ∏ i, (C (a i) + C (c i) * G i) ^ d i =
      ∑ k : (∀ i, Fin (e i + 1)),
        C (∏ i, (((d i).choose (k i) : ℂ) * a i ^ (d i - k i) * c i ^ (k i : ℕ))) *
          ∏ i, G i ^ (k i : ℕ) := by
    simp_rw [fun i => shifted_pow_expansion (a i) (c i) (G i) (d i) (e i) (hde i)]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hprod, Finset.mul_sum, finsetSum_coeff, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm, coeff_C_mul, coeff_one_add_X_pow_mul, Finset.mul_sum]

/-- Before expanding: the cleared entry as one polynomial coefficient with Gaussian centres. -/
theorem cleared_entry_eq_coeff (T q e : Fin m → ℕ) (p : Fin m → ℤ) (hq : ∀ i, q i ≠ 0)
    (j s h : ℕ) (β α : Fin m → ℕ) (hβα : ∀ i, β i ≤ α i) :
    (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) *
      (∏ i, (q i : ℂ) ^ α i) / (∏ i, (q i : ℂ) ^ β i) *
      InterpolationMatrix.entry (fun i => 2 * Complex.I * (p i : ℂ) / (q i : ℂ))
        (fun i => InterpolationMatrix.truncatedLog (T i)) j s β h α =
    (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) * (∏ i, ((α i).choose (β i) : ℂ)) *
      ((1 + X) ^ h * ∏ i, (C ((j : ℂ) * (2 * Complex.I * (p i : ℂ))) +
        C (q i : ℂ) * InterpolationMatrix.truncatedLog (T i)) ^ (α i - β i)).coeff s := by
  have hqC : ∀ i, (q i : ℂ) ≠ 0 := fun i => by exact_mod_cast hq i
  have hratio : (∏ i, (q i : ℂ) ^ α i) / (∏ i, (q i : ℂ) ^ β i) =
      ∏ i, (q i : ℂ) ^ (α i - β i) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [div_eq_mul_inv] using (pow_sub₀ (q i : ℂ) (hqC i) (hβα i)).symm
  have hz (i : Fin m) : C (q i : ℂ) *
      (C ((j : ℂ) * (2 * Complex.I * (p i : ℂ) / (q i : ℂ))) +
        InterpolationMatrix.truncatedLog (T i)) =
      C ((j : ℂ) * (2 * Complex.I * (p i : ℂ))) +
        C (q i : ℂ) * InterpolationMatrix.truncatedLog (T i) := by
    rw [mul_add, ← map_mul]
    congr 2
    field_simp [hqC i]
  have hscalar := InterpolationMatrix.scalar_product_mul_coeff (fun i => (q i : ℂ))
    (fun i => α i - β i) ((1 + X) ^ h)
    (fun i => C ((j : ℂ) * (2 * Complex.I * (p i : ℂ) / (q i : ℂ))) +
      InterpolationMatrix.truncatedLog (T i)) s
  simp_rw [hz] at hscalar
  rw [mul_div_assoc, hratio, InterpolationMatrix.entry_eq_binomial_product, ← hscalar]
  ring

/-- **Row expansion.** The cleared entry in row `(j, s, β)` and column `(h, α)` is a sum over
`σ ≤ s` and shifts `k ≤ e` of `(∏ i, q i ^ k i) * expansionScalar * pureEntry`, where the pure
functional has label `(j, σ, β + k)`. -/
theorem cleared_entry_expansion (T q e : Fin m → ℕ) (p : Fin m → ℤ) (hq : ∀ i, q i ≠ 0)
    (j s h : ℕ) (β α : Fin m → ℕ) (hα : ∀ i, α i ≤ e i) :
    (∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) *
      (∏ i, (q i : ℂ) ^ α i) / (∏ i, (q i : ℂ) ^ β i) *
      InterpolationMatrix.entry (fun i => 2 * Complex.I * (p i : ℂ) / (q i : ℂ))
        (fun i => InterpolationMatrix.truncatedLog (T i)) j s β h α =
    ∑ σ : Fin (s + 1), ∑ k : (∀ i, Fin (e i + 1)),
      (∏ i, (q i : ℂ) ^ (k i : ℕ)) * expansionScalar T e s β σ (fun i => (k i : ℕ)) *
        ((pureEntry p j σ (fun i => β i + k i) h α : GaussianInt) : ℂ) := by
  classical
  by_cases hβα : ∀ i, β i ≤ α i
  swap
  · rw [InterpolationMatrix.entry_eq_zero_of_not_le _ _ _ _ _ _ _ hβα, mul_zero]
    push Not at hβα
    obtain ⟨i0, hi0⟩ := hβα
    symm
    apply Finset.sum_eq_zero
    intro σ _
    apply Finset.sum_eq_zero
    intro k _
    have hzero : (∏ i, ((α i).choose (β i + k i) : ℂ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i0)
      have hlt : α i0 < β i0 + k i0 := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [pureEntry_cast, hzero]
    ring
  rw [cleared_entry_eq_coeff T q e p hq j s h β α hβα,
    coeff_product_expansion (fun i => (j : ℂ) * (2 * Complex.I * (p i : ℂ)))
      (fun i => (q i : ℂ)) (fun i => InterpolationMatrix.truncatedLog (T i))
      (fun i => α i - β i) e (fun i => (Nat.sub_le _ _).trans (hα i)) h s,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hkey : (∏ i, ((α i).choose (β i) : ℂ)) *
      (∏ i, (((α i - β i).choose (k i) : ℂ) *
        ((j : ℂ) * (2 * Complex.I * (p i : ℂ))) ^ (α i - β i - k i) * (q i : ℂ) ^ (k i : ℕ))) =
      (∏ i, (q i : ℂ) ^ (k i : ℕ)) * (∏ i, ((β i + k i).choose (k i) : ℂ)) *
        (∏ i, ((α i).choose (β i + k i) : ℂ)) *
        ∏ i, ((j : ℂ) * (2 * Complex.I * (p i : ℂ))) ^ (α i - (β i + k i)) := by
    simp only [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hc : ((α i).choose (β i) : ℂ) * ((α i - β i).choose (k i) : ℂ) =
        ((α i).choose (β i + k i) : ℂ) * ((β i + k i).choose (k i) : ℂ) := by
      exact_mod_cast choose_mul_choose_sub (α i) (β i) (k i)
    rw [Nat.sub_sub]
    linear_combination
      (((j : ℂ) * (2 * Complex.I * (p i : ℂ))) ^ (α i - (β i + k i)) * (q i : ℂ) ^ (k i : ℕ)) * hc
  rw [pureEntry_cast]
  unfold expansionScalar
  linear_combination
    ((∏ i, (Nat.lcmUpto (T i) : ℂ) ^ e i) * (h.choose σ : ℂ) *
      (∏ i, InterpolationMatrix.truncatedLog (T i) ^ (k i : ℕ)).coeff (s - σ)) * hkey

end SameBase

end PiExponent

end OAI
