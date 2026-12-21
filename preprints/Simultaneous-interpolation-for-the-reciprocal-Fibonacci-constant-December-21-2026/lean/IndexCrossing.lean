module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace FibonacciSpacing
open Matrix

variable {R : Type*} [CommRing R]

/-- Over any commutative coefficient ring, a singular 2×2 matrix with a
unit entry has kernel equal to the image of its adjugate. -/
theorem kernel_mem_adjugate_image (A : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 2) (h : IsUnit (A i j)) (v : Fin 2 → R)
    (hv : A.mulVec v = 0) :
    ∃ w : Fin 2 → R, A.adjugate.mulVec w = v := by
  obtain ⟨u, hu⟩ := h
  have hr (k : Fin 2) : A k 0 * v 0 + A k 1 * v 1 = 0 := by
    have H := congrFun hv k
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using H
  have hunit : (↑(u⁻¹) : R) * A i j = 1 := by rw [← hu]; simp
  fin_cases i <;> fin_cases j
  · change (↑(u⁻¹) : R) * A 0 0 = 1 at hunit
    refine ⟨![0, ↑(u⁻¹) * v 1], ?_⟩
    funext k
    fin_cases k <;> simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination -(↑(u⁻¹) : R) * hr 0 + v 0 * hunit
    · linear_combination v 1 * hunit
  · change (↑(u⁻¹) : R) * A 0 1 = 1 at hunit
    refine ⟨![0, -(↑(u⁻¹) : R) * v 0], ?_⟩
    funext k
    fin_cases k <;> simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination v 0 * hunit
    · linear_combination -(↑(u⁻¹) : R) * hr 0 + v 1 * hunit
  · change (↑(u⁻¹) : R) * A 1 0 = 1 at hunit
    refine ⟨![-(↑(u⁻¹) : R) * v 1, 0], ?_⟩
    funext k
    fin_cases k <;> simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination -(↑(u⁻¹) : R) * hr 1 + v 0 * hunit
    · linear_combination v 1 * hunit
  · change (↑(u⁻¹) : R) * A 1 1 = 1 at hunit
    refine ⟨![↑(u⁻¹) * v 0, 0], ?_⟩
    funext k
    fin_cases k <;> simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination v 0 * hunit
    · linear_combination -(↑(u⁻¹) : R) * hr 1 + v 1 * hunit

/-- This is the local cancellation used when the intervening modulus has
already been divided out of a charged remainder. -/
theorem after_division_crossing
    (L M : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) (hu : IsUnit (L i j))
    (hLM : L * M = 0) (y : Fin 2 → R) (hy : y ᵥ* L.adjugate = 0) :
    y ᵥ* M = 0 := by
  ext k
  have hcol : L.mulVec (fun l => M l k) = 0 := by
    funext l
    exact congrFun (congrFun hLM l) k
  obtain ⟨w, hw⟩ := kernel_mem_adjugate_image L i j hu _ hcol
  have H : (y ᵥ* M) k = y ⬝ᵥ (L.adjugate.mulVec w) := by
    rw [hw]
    rfl
  rw [H, Matrix.dotProduct_mulVec, hy, zero_dotProduct]
  rfl


/-- A positive condition annihilates the negative image at a crossing
between two endpoint matrices. -/
theorem middle_crossing
    (L M : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) (hu : IsUnit (L i j))
    (hML : M * L = 0) (y : Fin 2 → R) (hy : y ᵥ* L = 0) :
    y ᵥ* M.adjugate = 0 := by
  have h := congrArg Matrix.adjugate hML
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_zero] at h
  have hu' : ∃ i j, IsUnit (L.adjugate i j) := by
    fin_cases i <;> fin_cases j
    · exact ⟨1, 1, by simpa [Matrix.adjugate_fin_two] using hu⟩
    · exact ⟨0, 1, by simpa [Matrix.adjugate_fin_two] using hu.neg⟩
    · exact ⟨1, 0, by simpa [Matrix.adjugate_fin_two] using hu.neg⟩
    · exact ⟨0, 0, by simpa [Matrix.adjugate_fin_two] using hu⟩
  obtain ⟨i', j', h'⟩ := hu'
  apply after_division_crossing _ _ i' j' h' h
  simpa only [Matrix.adjugate_adjugate', Fintype.card_fin, Nat.sub_self, pow_zero, one_smul] using hy

/-- If a modulus has already been removed and its square divides the
determinant, the divided row still annihilates the adjugate at the root. -/
theorem divided_row_adjugate [NoZeroDivisors R]
    (L : Matrix (Fin 2) (Fin 2) R) (H a : R) (hH : H ≠ 0)
    (F Y : Fin 2 → R) (hY : H • Y = F ᵥ* L) (hd : L.det = H ^ 2 * a) :
    Y ᵥ* L.adjugate = (H * a) • F := by
  have h := congrArg (fun v => v ᵥ* L.adjugate) hY
  simp only [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate,
    Matrix.vecMul_smul, Matrix.vecMul_one, hd] at h
  funext k
  have hk := congrFun h k
  simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
  apply mul_left_cancel₀ hH
  rw [hk]
  ring
end FibonacciSpacing
