import OAI.NumberTheory.PiExponent.Approximation.Arithmetic
import OAI.NumberTheory.PiExponent.Approximation.MatrixTranslation

/-!
# Determinants whose rows carry a common base: the abstract divisibility step

This file is the abstract core of Lemma C in `HANDOFF.md` (same-base arithmetic bound).

Suppose every entry of a square complex matrix `N` is a sum, over choices `t` available to its
row, of `g ^ (exponent) * (Gaussian integer) * (entry of a Gaussian-integer "pure" row)`.
Expanding the determinant row by row writes it as a sum over choice functions `f`. If every `f`
whose pure rows have nonzero determinant carries total exponent at least `E`, then
`det N = g ^ E * (Gaussian integer)`, so a nonzero determinant has norm at least `g ^ E`.

OpenAI's argument is the case `E = 0`: a nonzero Gaussian integer has norm at least `1`.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ι → Type*} [∀ i, Fintype (δ i)]

/-- Row-by-row expansion of the determinant, with the powers of `g` collected. -/
theorem det_row_expansion (N : Matrix ι ι ℂ) (g : ℕ)
    (e : ∀ i, δ i → ℕ) (z : ∀ i, δ i → GaussianInt) (C : ∀ i, δ i → ι → GaussianInt)
    (hN : ∀ i j, N i j = ∑ t, ((g : ℂ) ^ e i t * (z i t : ℂ)) * (C i t j : ℂ)) :
    N.det = ∑ f : (∀ i, δ i), (g : ℂ) ^ (∑ i, e i (f i)) *
      ((∏ i, z i (f i) : GaussianInt) : ℂ) *
      ((Matrix.det (fun i j => C i (f i) j) : GaussianInt) : ℂ) := by
  classical
  have hNfun : N = fun i j => ∑ t, ((g : ℂ) ^ e i t * (z i t : ℂ)) * (C i t j : ℂ) := by
    funext i j
    exact hN i j
  rw [hNfun, MatrixTranslation.det_dependent_row_sum
    (fun i t => (g : ℂ) ^ e i t * (z i t : ℂ)) (fun i t j => (C i t j : ℂ))]
  apply Finset.sum_congr rfl
  intro f _
  have hdetC : Matrix.det (fun i j => (C i (f i) j : ℂ)) =
      ((Matrix.det (fun i j => C i (f i) j) : GaussianInt) : ℂ) :=
    (RingHom.map_det GaussianInt.toComplex (Matrix.of fun i j => C i (f i) j)).symm
  rw [hdetC, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod]

/-- If no choice of pure rows has a nonzero determinant, the determinant vanishes. -/
theorem det_eq_zero_of_pure_det_eq_zero (N : Matrix ι ι ℂ) (g : ℕ)
    (e : ∀ i, δ i → ℕ) (z : ∀ i, δ i → GaussianInt) (C : ∀ i, δ i → ι → GaussianInt)
    (hN : ∀ i j, N i j = ∑ t, ((g : ℂ) ^ e i t * (z i t : ℂ)) * (C i t j : ℂ))
    (hC : ∀ f : (∀ i, δ i), Matrix.det (fun i j => C i (f i) j) = 0) :
    N.det = 0 := by
  rw [det_row_expansion N g e z C hN]
  apply Finset.sum_eq_zero
  intro f _
  rw [hC f, map_zero, mul_zero]

/-- The divisibility statement: `det N` is `g ^ E` times a Gaussian integer. -/
theorem det_eq_pow_mul_gaussian (N : Matrix ι ι ℂ) (g E : ℕ)
    (e : ∀ i, δ i → ℕ) (z : ∀ i, δ i → GaussianInt) (C : ∀ i, δ i → ι → GaussianInt)
    (hN : ∀ i j, N i j = ∑ t, ((g : ℂ) ^ e i t * (z i t : ℂ)) * (C i t j : ℂ))
    (hE : ∀ f : (∀ i, δ i), Matrix.det (fun i j => C i (f i) j) ≠ 0 → E ≤ ∑ i, e i (f i)) :
    ∃ W : GaussianInt, N.det = (g : ℂ) ^ E * (W : ℂ) := by
  classical
  refine ⟨∑ f : (∀ i, δ i),
    if Matrix.det (fun i j => C i (f i) j) = 0 then 0
    else (g : GaussianInt) ^ (∑ i, e i (f i) - E) * (∏ i, z i (f i)) *
      Matrix.det (fun i j => C i (f i) j), ?_⟩
  rw [det_row_expansion N g e z C hN, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h0 : Matrix.det (fun i j => C i (f i) j) = 0
  · simp only [h0, ↓reduceIte, map_zero, mul_zero]
  · simp only [h0, ↓reduceIte]
    have hle := hE f h0
    have hpow : (g : ℂ) ^ (∑ i, e i (f i)) =
        (g : ℂ) ^ E * (g : ℂ) ^ (∑ i, e i (f i) - E) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow, map_mul, map_mul, map_pow, map_natCast]
    ring

/-- A nonzero determinant of this shape has norm at least `g ^ E`. -/
theorem pow_le_norm_det_of_row_expansion (N : Matrix ι ι ℂ) (g E : ℕ)
    (e : ∀ i, δ i → ℕ) (z : ∀ i, δ i → GaussianInt) (C : ∀ i, δ i → ι → GaussianInt)
    (hN : ∀ i j, N i j = ∑ t, ((g : ℂ) ^ e i t * (z i t : ℂ)) * (C i t j : ℂ))
    (hE : ∀ f : (∀ i, δ i), Matrix.det (fun i j => C i (f i) j) ≠ 0 → E ≤ ∑ i, e i (f i))
    (hdet : N.det ≠ 0) :
    (g : ℝ) ^ E ≤ ‖N.det‖ := by
  obtain ⟨W, hW⟩ := det_eq_pow_mul_gaussian N g E e z C hN hE
  have hW0 : W ≠ 0 := by
    rintro rfl
    apply hdet
    rw [hW, map_zero, mul_zero]
  have h1 := Arithmetic.gaussian_norm_one_le W hW0
  rw [hW, norm_mul, norm_pow, Complex.norm_natCast]
  exact le_mul_of_one_le_right (by positivity) h1

/-- Logarithmic form with a real lower bound `B` for the exponent of every admissible choice.
The power `E` is taken to be the smallest total exponent among the admissible choices. -/
theorem le_log_norm_det_of_row_expansion (N : Matrix ι ι ℂ) (g : ℕ) (hg : 1 ≤ g) (B : ℝ)
    (e : ∀ i, δ i → ℕ) (z : ∀ i, δ i → GaussianInt) (C : ∀ i, δ i → ι → GaussianInt)
    (hN : ∀ i j, N i j = ∑ t, ((g : ℂ) ^ e i t * (z i t : ℂ)) * (C i t j : ℂ))
    (hB : ∀ f : (∀ i, δ i), Matrix.det (fun i j => C i (f i) j) ≠ 0 →
      B ≤ ((∑ i, e i (f i) : ℕ) : ℝ) * Real.log g)
    (hdet : N.det ≠ 0) :
    B ≤ Real.log ‖N.det‖ := by
  classical
  have hex : ∃ f : (∀ i, δ i), Matrix.det (fun i j => C i (f i) j) ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hdet (det_eq_zero_of_pure_det_eq_zero N g e z C hN hne)
  let S : Finset (∀ i, δ i) :=
    Finset.univ.filter fun f => Matrix.det (fun i j => C i (f i) j) ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨f, hf⟩ := hex
    exact ⟨f, by simp [S, hf]⟩
  obtain ⟨f0, hf0, hmin⟩ := S.exists_min_image (fun f => ∑ i, e i (f i)) hS
  have hf0' : Matrix.det (fun i j => C i (f0 i) j) ≠ 0 := by
    simpa [S] using hf0
  have hE : ∀ f : (∀ i, δ i), Matrix.det (fun i j => C i (f i) j) ≠ 0 →
      ∑ i, e i (f0 i) ≤ ∑ i, e i (f i) := fun f hf => hmin f (by simp [S, hf])
  have hpow := pow_le_norm_det_of_row_expansion N g _ e z C hN hE hdet
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  have hlog : ((∑ i, e i (f0 i) : ℕ) : ℝ) * Real.log g ≤ Real.log ‖N.det‖ := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hgpos _) hpow
  exact (hB f0 hf0').trans hlog

end SameBase

end PiExponent

end OAI
