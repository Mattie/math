import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic

namespace PiClose

open scoped BigOperators
open MvPolynomial

variable {𝕜 R ι : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing R] [Algebra 𝕜 R] [Fintype ι]

omit [CharZero 𝕜] in
theorem derivative_aeval_sum (δ : Derivation 𝕜 R R) (z : ι → R) (P : MvPolynomial ι 𝕜) :
    δ (aeval z P) = ∑ i, δ (z i) * aeval z (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, mul_add, Finset.sum_add_distrib]
  | mul_X P j hP =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hP, map_add,
      mul_add, ← mul_assoc, Finset.sum_add_distrib]
    have hfirst : ∑ i, δ (z i) * z j * aeval z (pderiv i P) =
        z j * (∑ i, δ (z i) * aeval z (pderiv i P)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hfirst]
    have hsecond : (∑ i, δ (z i) * aeval z P * aeval z (pderiv i (X j : MvPolynomial ι 𝕜))) =
        aeval z P * δ (z j) := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij
        simp [pderiv_X_of_ne (Ne.symm hij)]
      · simp
    rw [hsecond]

omit [CharZero 𝕜] [Fintype ι] in
private theorem totalDegree_pderiv_lt (P : MvPolynomial ι 𝕜) (hP : 0 < P.totalDegree) (i : ι) :
    (pderiv i P).totalDegree < P.totalDegree := by
  rw [totalDegree, Finset.sup_lt_iff hP]
  intro α hα
  have hc : (pderiv i P).coeff α ≠ 0 := mem_support_iff.mp hα
  rw [coeff_pderiv] at hc
  have hu : α + Finsupp.single i 1 ∈ P.support :=
    mem_support_iff.mpr fun hh => hc (by simp [hh])
  have hd := le_totalDegree hu
  change Finsupp.degree (α + Finsupp.single i 1) ≤ _ at hd
  change Finsupp.degree α < _
  rw [map_add, Finsupp.degree_single] at hd
  omega

omit [Fintype ι] in
private theorem eq_C_of_pderiv_zero (P : MvPolynomial ι 𝕜) (hP : ∀ i, pderiv i P = 0) :
    P = C (P.coeff 0) := by
  classical
  ext α
  by_cases hα : α = 0
  · simp [hα]
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hα (Finsupp.ext hn)
  have hsub := Finsupp.sub_add_single_one_cancel hi
  have heq := congrArg (fun q : MvPolynomial ι 𝕜 => q.coeff (α - Finsupp.single i 1)) (hP i)
  rw [coeff_pderiv, hsub] at heq
  change _ = (0 : 𝕜) at heq
  have hn : (((α - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : 𝕜) + 1 ≠ 0 :=
    Nat.cast_add_one_ne_zero _
  rw [coeff_C_of_ne_zero hα]
  exact (mul_eq_zero.mp heq).resolve_right hn

/-- A nonzero formal Jacobian excludes any polynomial relation. -/
theorem aeval_injective_of_derivation_det_ne_zero [Nontrivial R] [NoZeroDivisors R] [DecidableEq ι]
    (z : ι → R) (δ : ι → Derivation 𝕜 R R)
    (hdet : (Matrix.of (fun i j => δ i (z j))).det ≠ 0) :
    Function.Injective (aeval z : MvPolynomial ι 𝕜 →ₐ[𝕜] R) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro P
  induction h : P.totalDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    intro hp
    have hzero (i : ι) : aeval z (pderiv i P) = 0 := by
      let J : Matrix ι ι R := Matrix.of (fun i j => δ i (z j))
      let a : ι → R := fun j => aeval z (pderiv j P)
      have hz : J.mulVec a = 0 := by
        ext i
        simpa only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, a, Pi.zero_apply, hp, map_zero]
          using (derivative_aeval_sum (δ i) z P).symm
      have ha := J.mulVec_injective_of_det_ne_zero hdet (hz.trans (Matrix.mulVec_zero _).symm)
      exact congrFun ha i
    by_cases hn : 0 < n
    · have hd (i) : pderiv i P = 0 := ih _ (h ▸ totalDegree_pderiv_lt P (h ▸ hn) i) _ rfl (hzero i)
      have hconst := eq_C_of_pderiv_zero P hd
      rw [hconst, aeval_C] at hp
      rw [hconst, (algebraMap 𝕜 R).injective (hp.trans (map_zero _).symm), map_zero]
    · have ht : P.totalDegree = 0 := by omega
      have hc := totalDegree_eq_zero_iff_eq_C.mp ht
      rw [hc, aeval_C] at hp
      rw [hc, (algebraMap 𝕜 R).injective (hp.trans (map_zero _).symm), map_zero]

end PiClose
