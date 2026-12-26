import OAI.NumberTheory.PiExponent.Jets.DifferentialConstant
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace PiClose

open scoped BigOperators
open KaehlerDifferential
open OAI.PiExponent

variable {𝕜 E ι : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]
    [Field E] [Algebra 𝕜 E] [Algebra.EssFiniteType 𝕜 E] [Fintype ι]

/-- A basis of translated additive coordinates is independent modulo constants,
so its exact differentials are independent over the constant field. -/
theorem independent_additive_differentials (x : ι → E)
    (hx : ∀ a : ι → 𝕜, (∃ c : 𝕜, algebraMap 𝕜 E c = ∑ i, a i • x i) →
      ∀ i, a i = 0) :
    LinearIndependent 𝕜 (fun i => D 𝕜 E (x i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have hD : D 𝕜 E (∑ i, a i • x i) = 0 := by
    change (D 𝕜 E).toLinearMap (∑ i, a i • x i) = 0
    simp only [map_sum, map_smul]
    exact ha
  exact hx a (constant_of_differential_eq_zero _ hD)

/-- If the multiplicative coordinate is nonconstant, its logarithmic
differential adds one independent direction over the constant field. -/
theorem independent_mixed_differentials (x : ι → E) (y : E)
    (hx : ∀ a : ι → 𝕜, (∃ c : 𝕜, algebraMap 𝕜 E c = ∑ i, a i • x i) →
      ∀ i, a i = 0)
    (hy : ∀ c : 𝕜, algebraMap 𝕜 E c ≠ y) :
    LinearIndependent 𝕜 (fun i : Option ι => i.elim (y⁻¹ • D 𝕜 E y) (fun i => D 𝕜 E (x i))) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  rw [Fintype.sum_option] at ha
  change a none • (y⁻¹ • D 𝕜 E y) + ∑ i, a (some i) • D 𝕜 E (x i) = 0 at ha
  let u : E := ∑ i, a (some i) • x i
  have hu : D 𝕜 E u = ∑ i, a (some i) • D 𝕜 E (x i) := by
    change (D 𝕜 E).toLinearMap u = _
    simp only [u, map_sum, map_smul]
    rfl
  rw [← hu] at ha
  have ha0 : a none = 0 := by
    by_contra hne
    have heq : D 𝕜 E ((-(a none)⁻¹ : 𝕜) • u) = y⁻¹ • D 𝕜 E y := by
      change (D 𝕜 E).toLinearMap ((-(a none)⁻¹ : 𝕜) • u) = _
      rw [map_smul]
      change (-(a none)⁻¹ : 𝕜) • D 𝕜 E u = _
      have hu' : D 𝕜 E u = -(a none • (y⁻¹ • D 𝕜 E y)) := eq_neg_of_add_eq_zero_right ha
      rw [hu', smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ hne, neg_smul, one_smul, neg_neg]
    exact let ⟨c, hc⟩ := constant_of_logarithmic_differential _ y heq
      hy c hc
  rw [ha0, zero_smul, zero_add] at ha
  have hrest := hx (fun i => a (some i)) (constant_of_differential_eq_zero u ha)
  intro i
  cases i with
  | none => exact ha0
  | some i => exact hrest i

end PiClose
