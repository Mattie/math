module

public import LambertGap.FractionMultiplicity

@[expose] public section

/-! Removing the base power after signed cyclotomic clearing. -/

namespace LambertGap.RootLocal

open Polynomial

noncomputable section

variable {R K : Type*} [CommRing R] [Field K]

theorem orderTop_rationalAtRoot_polynomial_of_eval_ne_zero (ζ : K) (P : Polynomial K)
    (h : P.eval ζ ≠ 0) :
    (rationalAtRoot ζ (algebraMap (Polynomial K) (RatFunc K) P)).orderTop = 0 := by
  have hP : P ≠ 0 := by
    intro hzero
    exact h (by simp [hzero])
  rw [rationalAtRoot_algebraMap, orderTop_polynomialAtRoot ζ hP,
    rootMultiplicity_eq_zero (show ¬P.IsRoot ζ from h)]
  rfl

private theorem orderTop_pow_of_orderTop_eq_zero (x : LaurentSeries K)
    (hx : x.orderTop = 0) (n : ℕ) : (x ^ n).orderTop = 0 := by
  induction n with
  | zero => rw [pow_zero, HahnSeries.orderTop_one]
  | succ n ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, hx, add_zero]

theorem orderTop_zpow_of_orderTop_eq_zero (x : LaurentSeries K)
    (hx : x.orderTop = 0) (n : ℤ) : (x ^ n).orderTop = 0 := by
  cases n with
  | ofNat n =>
    change (x ^ (n : ℤ)).orderTop = 0
    simpa only [zpow_natCast] using orderTop_pow_of_orderTop_eq_zero x hx n
  | negSucc n =>
    have hne : x ≠ 0 := by
      intro h
      rw [h, HahnSeries.orderTop_zero] at hx
      exact WithTop.top_ne_coe hx
    have hinv := congrArg HahnSeries.orderTop (mul_inv_cancel₀ hne)
    rw [HahnSeries.orderTop_mul, hx, zero_add, HahnSeries.orderTop_one] at hinv
    simpa only [zpow_negSucc, inv_pow] using orderTop_pow_of_orderTop_eq_zero x⁻¹ hinv (n + 1)

/-- If a rational function becomes an integral polynomial after multiplication
by a power of the base, a lower bound on its order at zero gives the indicated
polynomial normalization. -/
theorem exists_polynomial_normalization (f : R →+* K) (hf : Function.Injective f)
    (P : Polynomial R) (B N : ℕ) (F : RatFunc K)
    (hP : algebraMap (Polynomial K) (RatFunc K) (P.map f) = RatFunc.X ^ B * F)
    (horder : ((N : ℤ) : WithTop ℤ) ≤ (rationalAtRoot 0 F).orderTop) :
    ∃ Q : Polynomial R,
      RatFunc.X ^ N * algebraMap (Polynomial K) (RatFunc K) (Q.map f) = F := by
  let φ := algebraMap (Polynomial K) (RatFunc K)
  have hX : (RatFunc.X : RatFunc K) ^ B ≠ 0 := by
    rw [← RatFunc.algebraMap_X]
    exact pow_ne_zero _ (RatFunc.algebraMap_ne_zero X_ne_zero)
  by_cases hzero : P.map f = 0
  · have hF : F = 0 := (mul_eq_zero.mp (by simpa only [hzero, map_zero] using hP.symm)).resolve_left hX
    exact ⟨0, by simp [hF]⟩
  have hfrac : φ ((X : Polynomial K) ^ B) * F = φ (P.map f) := by
    simpa only [φ, map_pow, RatFunc.algebraMap_X] using hP.symm
  have hm := orderTop_rationalAtRoot_fraction (0 : K) hzero (pow_ne_zero _ X_ne_zero) hfrac
  have hM (b : ℕ) : ((X : Polynomial K) ^ b).rootMultiplicity 0 = b := by
    simpa only [map_zero, sub_zero] using (rootMultiplicity_X_sub_C_pow (0 : K) b)
  rw [hm, hM, WithTop.coe_le_coe] at horder
  have hle : B + N ≤ (P.map f).rootMultiplicity 0 := by omega
  have hdiv : (X : Polynomial R) ^ (B + N) ∣ P := by
    apply (Polynomial.map_dvd_map f hf (monic_X.pow _)).mp
    rw [Polynomial.map_pow, map_X]
    exact (pow_dvd_pow _ hle).trans
      (by simpa only [map_zero, sub_zero] using pow_rootMultiplicity_dvd (P.map f) (0 : K))
  obtain ⟨Q, hQ⟩ := hdiv
  refine ⟨Q, mul_left_cancel₀ hX ?_⟩
  rw [← hP, hQ]
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_mul, map_pow,
    RatFunc.algebraMap_X, pow_add, mul_assoc]

end

end LambertGap.RootLocal
