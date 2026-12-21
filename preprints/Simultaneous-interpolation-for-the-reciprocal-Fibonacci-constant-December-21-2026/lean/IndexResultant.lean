module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

namespace FibonacciSpacing
open Polynomial
open scoped BigOperators

variable {R K : Type*} [CommRing R] [Field K]

/-- Multiplication by a polynomial in the integral power basis of a monic quotient. -/
noncomputable def quotientMulMatrix (G P : R[X]) (hG : G.Monic) :
    Matrix (Fin G.natDegree) (Fin G.natDegree) R :=
  let b : Module.Basis (Fin G.natDegree) R (AdjoinRoot G) := (AdjoinRoot.powerBasis' hG).basis
  LinearMap.toMatrix b b (Algebra.lmul R (AdjoinRoot G) (AdjoinRoot.mk G P))

/-- Diagonalize multiplication by evaluating at all the distinct roots in a
splitting field. The power basis and evaluation matrix also work integrally
before applying the coefficient homomorphism. -/
theorem quotientMulMatrix_det_eval (G P : R[X]) (hG : G.Monic) (f : R →+* K)
    (x : Fin G.natDegree → K) (hx : Function.Injective x)
    (hr : ∀ i, G.eval₂ f (x i) = 0) :
    f (quotientMulMatrix G P hG).det = ∏ i, P.eval₂ f (x i) := by
  let b : Module.Basis (Fin G.natDegree) R (AdjoinRoot G) := (AdjoinRoot.powerBasis' hG).basis
  let V := Matrix.vandermonde x
  let M := quotientMulMatrix G P hG
  let p := fun i => P.eval₂ f (x i)
  let ev := fun i => AdjoinRoot.lift f (x i) (hr i)
  have hev (i j) : ev i (b j) = (x i) ^ (j : ℕ) := by
    have hb : b j = AdjoinRoot.root G ^ (j : ℕ) :=
      (AdjoinRoot.powerBasis' hG).basis_eq_pow j
    rw [hb]
    change ev i (AdjoinRoot.root G ^ (j : ℕ)) = _
    rw [map_pow, AdjoinRoot.lift_root]
  have heval (i) : ev i (AdjoinRoot.mk G P) = p i :=
    AdjoinRoot.lift_mk (hr i) P
  have hm : V * f.mapMatrix M = Matrix.diagonal p * V := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    change (∑ k : Fin G.natDegree, (x i) ^ (k : ℕ) * f (M k j)) =
      p i * (x i) ^ (j : ℕ)
    have hsum := congrArg (ev i) (b.sum_repr (AdjoinRoot.mk G P * b j))
    rw [map_sum] at hsum
    conv at hsum => rhs; rw [map_mul, heval, hev]
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Algebra.smul_def, map_mul, hev]
    change _ = ev i (algebraMap R (AdjoinRoot G)
      (b.repr (AdjoinRoot.mk G P * b j) k)) * _
    have hv (r : R) : ev i (algebraMap R (AdjoinRoot G) r) = f r :=
      AdjoinRoot.lift_of (hr i)
    rw [hv]
    have hmjk : M k j = b.repr (AdjoinRoot.mk G P * b j) k := by
      change (LinearMap.toMatrix b b (Algebra.lmul R (AdjoinRoot G) (AdjoinRoot.mk G P))) k j = _
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [hmjk]
    exact mul_comm _ _
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det] at hd
  have hv := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  exact mul_left_cancel₀ hv (hd.trans (mul_comm _ _))


/-- The determinant of integral multiplication is the resultant once the
chosen coefficient field splits the monic quotient into distinct roots. -/
theorem quotientMulMatrix_det_resultant (G P : R[X]) (hG : G.Monic)
    (f : R →+* K) (hf : Function.Injective f)
    (x : Fin G.natDegree → K) (hx : Function.Injective x)
    (hr : ∀ i, G.eval₂ f (x i) = 0)
    (hS : (G.map f).Splits)
    (henum : (G.map f).roots = Finset.univ.val.map x) :
    (quotientMulMatrix G P hG).det = Polynomial.resultant G P := by
  apply hf
  rw [quotientMulMatrix_det_eval G P hG f x hx hr, ← Polynomial.resultant_map_map]
  conv_rhs => rw [← Polynomial.natDegree_map_eq_of_injective hf (p := G)]
  rw [Polynomial.resultant_eq_prod_eval _ _ _ Polynomial.natDegree_map_le hS,
    (hG.map f).leadingCoeff, one_pow, one_mul, henum, Multiset.map_map]
  exact Finset.prod_congr rfl (fun i _ => (Polynomial.eval₂_eq_eval_map f))
end FibonacciSpacing
