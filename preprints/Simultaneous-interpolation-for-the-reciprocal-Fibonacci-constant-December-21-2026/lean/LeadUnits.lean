module

public import Support

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
open Thin Polynomial
namespace FibFrame.Packed

def bar (z : O) : O := ⟨z.re+z.im,-z.im⟩

theorem highA_unit : IsUnit highA := by
  have h : highA * (-bar highA) = 1 := by
    apply QuadraticAlgebra.ext <;> decide +kernel
  exact ⟨⟨highA,_,h,(mul_comm ..).trans h⟩,rfl⟩

theorem highD_unit : IsUnit highD := by
  have h : highD * bar highD = 1 := by
    apply QuadraticAlgebra.ext <;> decide +kernel
  exact ⟨⟨highD,_,h,(mul_comm ..).trans h⟩,rfl⟩

theorem candidateA_top : candidateA.poly.coeff 565 = highA := by
  have h : middleA.poly.natDegree ≤ 550 := middleA.safe.deg.trans (by decide +kernel)
  rw [candidateA,coreA,Code.poly_mul, Code.poly_term, show 565=552+13 by decide,coeff_X_pow_mul,
    Code.poly_add,Code.poly_add,Code.poly_const,Code.poly_mul,Code.poly_mul,Code.poly_term,
    Code.poly_term,pow_one,Code.poly_const,coeff_add,coeff_add,coeff_X_mul,coeff_eq_zero_of_natDegree_lt
      (show middleA.poly.natDegree < 551 by omega),coeff_C,mul_comm (X^552),coeff_C_mul_X_pow]
  simp

theorem candidateD_top : candidateD.poly.coeff 578 = highD := by
  have h : middleD.poly.natDegree ≤ 576 := middleD.safe.deg.trans (by decide +kernel)
  rw [candidateD,coreD,Code.poly_mul, Code.poly_term, pow_zero,one_mul,
    Code.poly_add,Code.poly_add,Code.poly_const,Code.poly_mul,Code.poly_mul,Code.poly_term,
    Code.poly_term,pow_one,Code.poly_const,coeff_add,coeff_add,coeff_X_mul,coeff_eq_zero_of_natDegree_lt
      (show middleD.poly.natDegree < 577 by omega),coeff_C,mul_comm (X^578),coeff_C_mul_X_pow]
  simp

theorem degree_A_map {R : Type*} [CommRing R] [Nontrivial R] (r : O →+* R) :
    (candidateA.poly.map r).natDegree = 565 := by
  apply le_antisymm (natDegree_map_le.trans (candidateA.safe.deg.trans (by decide +kernel)))
  apply le_natDegree_of_ne_zero
  rw [coeff_map,candidateA_top]
  exact (highA_unit.map r).ne_zero

theorem degree_D_map {R : Type*} [CommRing R] [Nontrivial R] (r : O →+* R) :
    (candidateD.poly.map r).natDegree = 578 := by
  apply le_antisymm (natDegree_map_le.trans (candidateD.safe.deg.trans (by decide +kernel)))
  apply le_natDegree_of_ne_zero
  rw [coeff_map,candidateD_top]
  exact (highD_unit.map r).ne_zero

theorem incl_injective : Function.Injective goldenOrderIncl :=
  QuadraticAlgebra.mapRingHom_injective (Int.castRingHom ℚ) 1 1
    (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)

end FibFrame.Packed
