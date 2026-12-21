module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace FibonacciSpacing

open Polynomial
open LaurentPolynomial

variable {R K : Type*} [CommRing R] [Field K]

/-- Agreement at infinitely many pairwise distinct nonzero arguments
certifies a Laurent identity with integral coefficients. -/
theorem laurent_eq_of_eval_eq (f : R →+* K) (hf : Function.Injective f)
    (x : ℕ → Kˣ) (hx : Function.Injective x)
    (P Q : R[T;T⁻¹]) (h : ∀ n, LaurentPolynomial.eval₂ f (x n) P =
      LaurentPolynomial.eval₂ f (x n) Q) : P = Q := by
  classical
  obtain ⟨a, A, ha⟩ := LaurentPolynomial.exists_T_pow (P-Q)
  have hzero (n : ℕ) : (A.map f).eval (↑(x n) : K) = 0 := by
    have he := congrArg (LaurentPolynomial.eval₂ f (x n)) ha
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, map_sub, h n, sub_self, zero_mul,
      Polynomial.eval₂_eq_eval_map] at he
    exact he
  have hA : A.map f = 0 := by
    by_contra hne
    let y : ℕ → {r : K // r ∈ (A.map f).roots.toFinset} := fun n =>
      ⟨x n, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).2 (hzero n))⟩
    have hy : Function.Injective y := by
      intro m n hmn
      exact hx (Units.ext (congrArg Subtype.val hmn))
    let := Finite.of_injective y hy
    exact not_finite ℕ
  rw [Polynomial.map_eq_zero_iff hf] at hA
  rw [hA, map_zero] at ha
  have hmul : (P-Q) * LaurentPolynomial.T a = 0 := ha.symm
  exact sub_eq_zero.mp ((LaurentPolynomial.isUnit_T _).mul_right_cancel (by simpa using hmul))

end FibonacciSpacing
