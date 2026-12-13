module

public import LambertGap.SignedClearing
public import LambertGap.RationalEvaluation
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Evaluating the signed polynomial identities at admissible bases. -/

namespace LambertGap.RootLocal

open Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

/-- The scalar signed product keeps negative exponents as reciprocals. -/
def signedCyclotomicValue (p : K) (L : ℕ) (allowance : ℕ → ℤ) : K :=
  ∏ i ∈ Finset.range L, (cyclotomic (i+1) K).eval p ^ allowance (i+1)

theorem cyclotomic_eval_ne_zero_of_geometric (p : K)
    (hgeom : ∀ k : ℕ, 0 < k → 1-p^k ≠ 0) (k : ℕ) (hk : 0 < k) :
    (cyclotomic k K).eval p ≠ 0 := by
  intro hz
  have h := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
    (cyclotomic.dvd_X_pow_sub_one k K) hz
  simp only [eval_sub, eval_pow, eval_X, eval_one] at h
  exact hgeom k hk (by rw [sub_eq_zero.mp h]; simp)

theorem signedCyclotomic_mem_regularAt (p : K)
    (hgeom : ∀ k : ℕ, 0 < k → 1-p^k ≠ 0) (L : ℕ) (a : ℕ → ℤ) :
    signedCyclotomic K L a ∈ regularAt p := by
  apply (regularAt p).prod_mem
  intro i hi
  apply zpow_mem_regularAt_of_eval_ne_zero (polynomial_mem_regularAt p _)
  simpa using cyclotomic_eval_ne_zero_of_geometric p hgeom (i+1) (Nat.succ_pos i)

theorem eval_signedCyclotomic (p : K)
    (hgeom : ∀ k : ℕ, 0 < k → 1-p^k ≠ 0) (L : ℕ) (a : ℕ → ℤ) :
    RatFunc.eval (RingHom.id K) p (signedCyclotomic K L a) =
      signedCyclotomicValue p L a := by
  unfold signedCyclotomic signedCyclotomicValue
  rw [eval_prod_regular _ _ (by
    intro i hi
    apply zpow_mem_regularAt_of_eval_ne_zero (polynomial_mem_regularAt p _)
    simpa using cyclotomic_eval_ne_zero_of_geometric p hgeom (i+1) (Nat.succ_pos i))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [eval_zpow_of_eval_ne_zero (polynomial_mem_regularAt p _)
    (by simpa using cyclotomic_eval_ne_zero_of_geometric p hgeom (i+1) (Nat.succ_pos i))]
  simp

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluate any signed polynomial identity at a base with no geometric poles. -/
theorem eval_signedPolynomial_identity (f : R →+* K) (P : Polynomial R)
    (p d Y : K) (hp : p ≠ 0) (hgeom : ∀ k : ℕ, 0 < k → 1-p^k ≠ 0)
    (rows cols : ι → ℤ) (B h L : ℕ) (a : ℕ → ℤ)
    (hP : algebraMap (Polynomial K) (RatFunc K) (P.map f) =
      RatFunc.X ^ B * RatFunc.C d ^ h * signedCyclotomic K L a * rationalDeterminant Y rows cols) :
    P.eval₂ f p = p ^ B * d ^ h * signedCyclotomicValue p L a *
      (Matrix.of fun i j => borderedEntry p Y (rows i) (cols j)).det := by
  let S := regularAt p
  have hx : (RatFunc.X : RatFunc K) ∈ S := by
    simpa using polynomial_mem_regularAt p (Polynomial.X : Polynomial K)
  have hd : RatFunc.C d ∈ S := by
    simpa using polynomial_mem_regularAt p (Polynomial.C d)
  have hs := signedCyclotomic_mem_regularAt p hgeom L a
  have hr : rationalDeterminant Y rows cols ∈ S :=
    denom_rationalDeterminant_eval_ne_zero p Y hp hgeom rows cols
  have he := congrArg (RatFunc.eval (RingHom.id K) p) hP
  rw [RatFunc.eval_mul (RingHom.id K) p
      (S.mul_mem (S.mul_mem (S.pow_mem hx _) (S.pow_mem hd _)) hs) hr,
    RatFunc.eval_mul (RingHom.id K) p (S.mul_mem (S.pow_mem hx _) (S.pow_mem hd _)) hs,
    RatFunc.eval_mul (RingHom.id K) p (S.pow_mem hx _) (S.pow_mem hd _)] at he
  have hxp : RatFunc.eval (RingHom.id K) p (RatFunc.X ^ B) = p^B := by
    simpa [evalRegularAt] using (evalRegularAt p).map_pow ⟨RatFunc.X,hx⟩ B
  have hdp : RatFunc.eval (RingHom.id K) p (RatFunc.C d ^ h) = d^h := by
    simpa [evalRegularAt] using (evalRegularAt p).map_pow ⟨RatFunc.C d,hd⟩ h
  simpa [eval_map, hxp, hdp,
    eval_signedCyclotomic p hgeom, eval_rationalDeterminant p Y hp hgeom] using he

variable [CharZero K]

/-- Signed cyclotomic clearing specializes to polynomial evaluation at every admissible base. -/
theorem exists_eval_signedClearedPolynomial
    (f : R →+* K) (hf : Function.Injective f) (d Y : R) (hd : f d ≠ 0)
    (rows cols : ι → ℤ) (L mR mC : ℕ)
    (hrows : ∀ i, -(mR : ℤ) ≤ rows i) (hcols : ∀ j, -(mC : ℤ) ≤ cols j)
    (hrowsUpper : ∀ i, rows i ≤ (L : ℤ)) (hcolsUpper : ∀ j, cols j ≤ (L : ℤ)) :
    ∃ P : Polynomial R, ∀ p : K, p ≠ 0 → (∀ k : ℕ, 0 < k → 1-p^k ≠ 0) →
      P.eval₂ f p = p ^ (Fintype.card ι * (L * max mR mC)) *
        f d ^ coreHeight rows cols * signedCyclotomicValue p L (signedAllowance rows cols) *
        (Matrix.of fun i j => borderedEntry p (f Y / f d) (rows i) (cols j)).det := by
  obtain ⟨P,hP⟩ := exists_signedClearedPolynomial f hf d Y hd rows cols L mR mC
    hrows hcols hrowsUpper hcolsUpper
  exact ⟨P, fun p hp hg => eval_signedPolynomial_identity f P p (f d) (f Y / f d)
    hp hg rows cols _ _ _ _ hP⟩

/-- A single integer polynomial gives every admissible scalar specialization of the fixed-gap clearer. -/
theorem exists_eval_signedClearedPolynomial_fixedGap (n : ℕ) (d c : ℤ) (hd : d ≠ 0) :
    ∃ P : Polynomial ℤ, ∀ p : K, p ≠ 0 → (∀ k : ℕ, 0 < k → 1-p^k ≠ 0) →
      P.eval₂ (Int.castRingHom K) p =
        p ^ (matrixSize n * ((1086 * n - 1) * borderWidth n)) *
        (d : K) ^ height n * signedCyclotomicValue p (1086 * n - 1) (signedClearerExponent n) *
        gapDeterminant n p ((c : K) / (d : K)) := by
  obtain ⟨P,hP⟩ := exists_signedClearedPolynomial_fixedGap (K := K) n d c hd
  exact ⟨P, fun p hp hg => eval_signedPolynomial_identity (Int.castRingHom K) P p
    (d : K) ((c : K) / (d : K)) hp hg (selectedIndex n) (selectedIndex n) _ _ _ _ hP⟩

/-- A single integer polynomial gives every admissible scalar specialization of the unequal-border clearer. -/
theorem exists_eval_signedClearedPolynomial_unequal (n : ℕ) (d c : ℤ) (hd : d ≠ 0) :
    ∃ P : Polynomial ℤ, ∀ p : K, p ≠ 0 → (∀ k : ℕ, 0 < k → 1-p^k ≠ 0) →
      P.eval₂ (Int.castRingHom K) p =
        p ^ (unequalSize n * ((174 * n - 1) * (9*n))) *
        (d : K) ^ (160*n) *
        signedCyclotomicValue p (174*n-1) (signedAllowance (unequalRow n) (unequalCol n)) *
        (Matrix.of fun i j => borderedEntry p ((c : K)/(d : K)) (unequalRow n i) (unequalCol n j)).det := by
  obtain ⟨P,hP⟩ := exists_signedClearedPolynomial_unequal (K := K) n d c hd
  exact ⟨P, fun p hp hg => eval_signedPolynomial_identity (Int.castRingHom K) P p
    (d : K) ((c : K) / (d : K)) hp hg (unequalRow n) (unequalCol n) _ _ _ _ hP⟩

/-- A real base greater than one avoids every geometric pole. -/
theorem geometric_nonzero_of_one_lt {p : ℝ} (hp : 1 < p) (k : ℕ) (hk : 0 < k) :
    1-p^k ≠ 0 := sub_ne_zero.mpr (ne_of_lt (one_lt_pow₀ hp (Nat.ne_of_gt hk)))

/-- The unequal-border signed clearer is an integer-polynomial value at every real base greater than one. -/
theorem exists_eval_signedClearedPolynomial_unequal_real (n : ℕ) (d c : ℤ) (hd : d ≠ 0) :
    ∃ P : Polynomial ℤ, ∀ p : ℝ, 1 < p →
      P.eval₂ (Int.castRingHom ℝ) p =
        p ^ (unequalSize n * ((174 * n - 1) * (9*n))) *
        (d : ℝ) ^ (160*n) *
        signedCyclotomicValue p (174*n-1) (signedAllowance (unequalRow n) (unequalCol n)) *
        (Matrix.of fun i j => borderedEntry p ((c : ℝ)/(d : ℝ)) (unequalRow n i) (unequalCol n j)).det := by
  obtain ⟨P,hP⟩ := exists_eval_signedClearedPolynomial_unequal (K := ℝ) n d c hd
  exact ⟨P, fun p hp => hP p (by linarith) (geometric_nonzero_of_one_lt hp)⟩
omit [CharZero K] in
/-- Evaluation also preserves the normalized identity with the prescribed base power on the left. -/
theorem eval_normalizedSignedPolynomial_identity (f : R →+* K) (P : Polynomial R)
    (p d Y : K) (hp : p ≠ 0) (hgeom : ∀ k : ℕ, 0 < k → 1-p^k ≠ 0)
    (rows cols : ι → ℤ) (N h L : ℕ) (a : ℕ → ℤ)
    (hP : RatFunc.X ^ N * algebraMap (Polynomial K) (RatFunc K) (P.map f) =
      RatFunc.C d ^ h * signedCyclotomic K L a * rationalDeterminant Y rows cols) :
    p ^ N * P.eval₂ f p = d ^ h * signedCyclotomicValue p L a *
      (Matrix.of fun i j => borderedEntry p Y (rows i) (cols j)).det := by
  have h := eval_signedPolynomial_identity f (Polynomial.X ^ N * P) p d Y hp hgeom
    rows cols 0 h L a (by simpa using hP)
  simpa using h

/-- Under an order-at-zero bound, the normalized scalar clearer is an integer-polynomial value. -/
theorem exists_eval_normalizedSignedClearedPolynomial
    (f : R →+* K) (hf : Function.Injective f) (d Y : R) (hd : f d ≠ 0)
    (rows cols : ι → ℤ) (L mR mC : ℕ)
    (hrows : ∀ i, -(mR : ℤ) ≤ rows i) (hcols : ∀ j, -(mC : ℤ) ≤ cols j)
    (hrowsUpper : ∀ i, rows i ≤ (L : ℤ)) (hcolsUpper : ∀ j, cols j ≤ (L : ℤ))
    (N : ℕ) (horder : ((N : ℤ) : WithTop ℤ) ≤
      (rationalAtRoot 0 (rationalDeterminant (f Y / f d) rows cols)).orderTop) :
    ∃ P : Polynomial R, ∀ p : K, p ≠ 0 → (∀ k : ℕ, 0 < k → 1-p^k ≠ 0) →
      p ^ N * P.eval₂ f p =
        f d ^ coreHeight rows cols * signedCyclotomicValue p L (signedAllowance rows cols) *
        (Matrix.of fun i j => borderedEntry p (f Y / f d) (rows i) (cols j)).det := by
  obtain ⟨P,hP⟩ := exists_normalizedSignedClearedPolynomial f hf d Y hd rows cols L mR mC
    hrows hcols hrowsUpper hcolsUpper N horder
  exact ⟨P, fun p hp hg => eval_normalizedSignedPolynomial_identity f P p (f d) (f Y / f d)
    hp hg rows cols _ _ _ _ hP⟩

/-- The normalized unequal-border polynomial used at real bases in the paper.
The normalization exponent is any nonnegative lower bound on the order at zero. -/
theorem exists_eval_normalizedSignedClearedPolynomial_unequal_real
    (n N : ℕ) (d c : ℤ) (hd : d ≠ 0)
    (horder : ((N : ℤ) : WithTop ℤ) ≤ (rationalAtRoot (0 : ℝ)
      (rationalDeterminant ((c : ℝ) / (d : ℝ)) (unequalRow n) (unequalCol n))).orderTop) :
    ∃ P : Polynomial ℤ, ∀ p : ℝ, 1 < p →
      p ^ N * P.eval₂ (Int.castRingHom ℝ) p =
        (d : ℝ) ^ (160 * n) *
        signedCyclotomicValue p (174 * n - 1)
          (signedAllowance (unequalRow n) (unequalCol n)) *
        (Matrix.of fun i j =>
          borderedEntry p ((c : ℝ) / (d : ℝ)) (unequalRow n i) (unequalCol n j)).det := by
  obtain ⟨P, hP⟩ := exists_eval_normalizedSignedClearedPolynomial (Int.castRingHom ℝ)
    Int.cast_injective d c (Int.cast_ne_zero.mpr hd) (unequalRow n) (unequalCol n)
    (174 * n - 1) (9 * n) (8 * n)
    (fun i => (unequalRow_bounds n i).1) (fun i => (unequalCol_bounds n i).1)
    (fun i => (unequalRow_bounds n i).2) (fun i => (unequalCol_bounds n i).2) N horder
  refine ⟨P, fun p hp => ?_⟩
  simpa only [Int.coe_castRingHom, coreHeight_unequal] using
    hP p (by linarith) (geometric_nonzero_of_one_lt hp)

end

end LambertGap.RootLocal
