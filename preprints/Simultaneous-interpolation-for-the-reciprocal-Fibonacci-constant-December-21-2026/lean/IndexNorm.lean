module

public import IndexResultant
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

namespace FibonacciSpacing

variable {S : Type*} [Ring S] [Module.Free ℤ S] [Module.Finite ℤ S]

/-- The index of a principal image is the absolute integral algebra norm. -/
theorem index_range_lmul (z : S) (hz : Function.Injective (Algebra.lmul ℤ S z)) :
    (Algebra.lmul ℤ S z).toAddMonoidHom.range.index = (Algebra.norm ℤ z).natAbs := by
  let f := Algebra.lmul ℤ S z
  let N := LinearMap.range f
  let e : S ≃ₗ[ℤ] N := LinearEquiv.ofInjective f hz
  have h := Submodule.natAbs_det_equiv N e.toAddEquiv
  change (Algebra.norm ℤ z).natAbs = N.toAddSubgroup.index at h
  exact h.symm

variable {R : Type*} [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R]

/-- Multiplication by the earlier moduli has index the absolute norm of
the determinant of multiplication in the current monic quotient. -/
theorem quotientMul_index (G P : Polynomial R) (hG : G.Monic)
    (hP : Function.Injective (Algebra.lmul ℤ (AdjoinRoot G) (AdjoinRoot.mk G P))) :
    (Algebra.lmul ℤ (AdjoinRoot G) (AdjoinRoot.mk G P)).toAddMonoidHom.range.index =
      (Algebra.norm ℤ (quotientMulMatrix G P hG).det).natAbs := by
  let b := (AdjoinRoot.powerBasis' hG).basis
  let c := Module.Free.chooseBasis ℤ R
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  let := Module.Free.of_basis (c.smulTower b)
  let := Module.Finite.of_basis (c.smulTower b)
  refine (index_range_lmul _ hP).trans ?_
  apply congrArg Int.natAbs
  exact (Algebra.norm_norm (R := ℤ) (S := R)).symm.trans (congrArg (Algebra.norm ℤ)
    (by
      change LinearMap.det (Algebra.lmul R (AdjoinRoot G) (AdjoinRoot.mk G P)) = _
      exact (LinearMap.det_toMatrix b _).symm))


omit [Module.Free ℤ R] [Module.Finite ℤ R] in
/-- A nonzero multiplication determinant implies injectivity on the integral quotient. -/
theorem quotientMul_injective [NoZeroDivisors R] (G P : Polynomial R) (hG : G.Monic)
    (hP : (quotientMulMatrix G P hG).det ≠ 0) :
    Function.Injective (Algebra.lmul ℤ (AdjoinRoot G) (AdjoinRoot.mk G P)) := by
  let b : Module.Basis (Fin G.natDegree) R (AdjoinRoot G) := (AdjoinRoot.powerBasis' hG).basis
  let m := Algebra.lmul R (AdjoinRoot G) (AdjoinRoot.mk G P)
  intro x y hxy
  change m x = m y at hxy
  have hM : Function.Injective ((quotientMulMatrix G P hG).mulVec) :=
    Matrix.mulVec_injective_of_det_ne_zero hP
  apply b.equivFun.injective
  apply hM
  change (LinearMap.toMatrix b b m).mulVec (b.repr x) =
    (LinearMap.toMatrix b b m).mulVec (b.repr y)
  rw [LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr, hxy]
end FibonacciSpacing
