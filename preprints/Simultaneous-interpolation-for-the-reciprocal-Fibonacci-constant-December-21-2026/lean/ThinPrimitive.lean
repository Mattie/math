module

public import ThinTransfer
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.EuclideanDomain

@[expose] public section

open Polynomial

namespace Thin

variable {R : Type*} [CommRing R]

def rowScale (f : R) (A : R × R) : R × R := (f * A.1, f * A.2)

theorem exists_multiplier_of_det_zero {A B : R × R}
    (hcop : IsCoprime A.1 A.2) (hdet : rowDet A B = 0) :
    ∃ f, B = rowScale f A := by
  obtain ⟨s, t, hc⟩ := hcop
  refine ⟨s * B.1 + t * B.2, Prod.ext ?_ ?_⟩
  · simp only [rowScale]
    unfold rowDet at hdet
    linear_combination -B.1 * hc - t * hdet
  · simp only [rowScale]
    unfold rowDet at hdet
    linear_combination -B.2 * hc + s * hdet

variable {K : Type*} [Field K]

noncomputable def transferRow (c : K) (t₀₀ t₀₁ t₁₀ t₁₁ : K[X])
    (A : K[X] × K[X]) : K[X] × K[X] :=
  (A.1.comp (C c * X) * t₀₀ + A.2.comp (C c * X) * t₁₀,
   A.1.comp (C c * X) * t₀₁ + A.2.comp (C c * X) * t₁₁)

theorem transferRow_scale (c : K) (t₀₀ t₀₁ t₁₀ t₁₁ f : K[X]) (A : K[X] × K[X]) :
    transferRow c t₀₀ t₀₁ t₁₀ t₁₁ (rowScale f A) =
      rowScale (f.comp (C c * X)) (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A) := by
  apply Prod.ext <;> simp only [transferRow, rowScale, mul_comp] <;> ring

theorem rowDet_scale {A B : R × R} (f g : R) :
    rowDet (rowScale f A) (rowScale g B) = f * g * rowDet A B := by
  unfold rowScale rowDet
  ring

set_option maxHeartbeats 600000 in
/-- Divide a nonzero invariant row by the gcd of its entries. Its
primitive polynomial representative has a polynomial multiplier for any
polynomial normalization of the transfer. -/
theorem primitive_of_invariant (c : K) (hc : c ≠ 0)
    (t₀₀ t₀₁ t₁₀ t₁₁ : K[X]) {A : K[X] × K[X]} (hA : A ≠ 0)
    (hdet : rowDet A (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A) = 0) :
    ∃ P : K[X] × K[X], IsCoprime P.1 P.2 ∧
      ∃ lambda : K[X], transferRow c t₀₀ t₀₁ t₁₀ t₁₁ P = rowScale lambda P := by
  classical
  let _ : GCDMonoid K[X] := EuclideanDomain.gcdMonoid _
  let f := GCDMonoid.gcd A.1 A.2
  have hf : f ≠ 0 := by
    by_cases h : A.1 = 0
    · exact gcd_ne_zero_of_right (fun h₂ => hA (Prod.ext h h₂))
    · exact gcd_ne_zero_of_left h
  let P := (A.1 / f, A.2 / f)
  have hP : IsCoprime P.1 P.2 := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hf
  have hfactor : A = rowScale f P :=
    Prod.ext (EuclideanDomain.mul_div_cancel' hf (gcd_dvd_left _ _)).symm
      (EuclideanDomain.mul_div_cancel' hf (gcd_dvd_right _ _)).symm
  have hlin : (C c * (X : K[X])).natDegree ≠ 0 := by
    simp [natDegree_C_mul hc]
  have hc' : f.comp (C c * X) ≠ 0 := by
    intro h
    obtain hh | ⟨_, heq⟩ := comp_eq_zero_iff.mp h
    · exact hf hh
    · exact hlin (by rw [heq, natDegree_C])
  rw [hfactor, transferRow_scale, rowDet_scale] at hdet
  have hPd := (mul_eq_zero.mp hdet).resolve_left (mul_ne_zero hf hc')
  exact ⟨P, hP, exists_multiplier_of_det_zero hP hPd⟩

end Thin
