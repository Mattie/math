module

public import LambertGap.CommonDenominator
public import LambertGap.CyclotomicProduct
public import LambertGap.FractionMultiplicity
public import LambertGap.LocalShapes
public import LambertGap.PolynomialNormalization
public import LambertGap.RationalBaseChange
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! Remove the excess cyclotomic factors from the common determinant numerator. -/

namespace LambertGap.RootLocal

open Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The paper's signed cyclotomic product in the rational function field. -/
def signedCyclotomic (K : Type*) [Field K] (L : ℕ) (allowance : ℕ → ℤ) : RatFunc K :=
  ∏ i ∈ Finset.range L, algebraMap (Polynomial K) (RatFunc K)
    (cyclotomic (i + 1) K) ^ allowance (i + 1)

private theorem cyclotomic_eval_ne_zero_at_zero (i : ℕ) :
    (cyclotomic (i + 1) K).eval 0 ≠ 0 := by
  intro h
  exact ((isRoot_cyclotomic_iff_charZero (Nat.succ_pos i)).mp h).ne_zero
    (Nat.succ_ne_zero i) rfl

theorem orderTop_signedCyclotomic_at_zero (L : ℕ) (allowance : ℕ → ℤ) :
    (rationalAtRoot (0 : K) (signedCyclotomic K L allowance)).orderTop = 0 := by
  induction L with
  | zero => simp [signedCyclotomic, HahnSeries.orderTop_one]
  | succ L ih =>
    rw [show signedCyclotomic K (L+1) allowance = signedCyclotomic K L allowance *
        algebraMap (Polynomial K) (RatFunc K) (cyclotomic (L+1) K) ^ allowance (L+1)
          from Finset.prod_range_succ _ _,
      map_mul, HahnSeries.orderTop_mul, ih, map_zpow₀]
    rw [orderTop_zpow_of_orderTop_eq_zero _
        (orderTop_rationalAtRoot_polynomial_of_eval_ne_zero 0 _ (cyclotomic_eval_ne_zero_at_zero L)),
      add_zero]

omit [CharZero K] in
private theorem cyclotomicProduct_mul_signed (L h : ℕ) (allowance : ℕ → ℤ)
    (hbound : ∀ e, allowance e ≤ (h : ℤ)) :
    algebraMap (Polynomial K) (RatFunc K)
        (cyclotomicProduct K L fun e => ((h : ℤ) - allowance e).toNat) *
      signedCyclotomic K L allowance =
      algebraMap (Polynomial K) (RatFunc K) (cyclotomicProduct K L fun _ => h) := by
  simp only [signedCyclotomic, cyclotomicProduct, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let z := algebraMap (Polynomial K) (RatFunc K) (cyclotomic (i + 1) K)
  have hz : z ≠ 0 :=
    RatFunc.algebraMap_ne_zero (cyclotomic.monic (i + 1) K).ne_zero
  have he : ((((h : ℤ) - allowance (i + 1)).toNat : ℕ) : ℤ) + allowance (i + 1) = h := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hbound (i + 1))), sub_add_cancel]
  simp only [map_pow]
  change z ^ ((h : ℤ) - allowance (i + 1)).toNat * z ^ allowance (i + 1) = z ^ h
  rw [← zpow_natCast, ← zpow_add₀ hz, he, zpow_natCast]

private theorem universalCyclotomic_pow (R : Type*) [CommRing R] (L h : ℕ) :
    universalCyclotomic R L ^ h = cyclotomicProduct R L (fun _ => h) := by
  simp only [universalCyclotomic, cyclotomicProduct, Finset.prod_pow]

private theorem map_universalCyclotomic {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (L : ℕ) :
    (universalCyclotomic R L).map f = universalCyclotomic S L := by
  simp only [universalCyclotomic, Polynomial.map_prod, map_cyclotomic]

private theorem rootMultiplicity_commonDenominator {ζ d : K} (hd : d ≠ 0)
    {e L : ℕ} (he : 0 < e) (heL : e ≤ L) (hζ : IsPrimitiveRoot ζ e) (B h : ℕ) :
    ((X : Polynomial K) ^ B * (C d * universalCyclotomic K L) ^ h).rootMultiplicity ζ = h := by
  rw [mul_pow, universalCyclotomic_pow, ← mul_assoc]
  have hX : ((X : Polynomial K) ^ B).rootMultiplicity ζ = 0 := by
    apply rootMultiplicity_eq_zero_iff.mpr
    intro hz
    exact False.elim (pow_ne_zero B (hζ.ne_zero he.ne') (by simpa [IsRoot] using hz))
  have hXC : (X : Polynomial K) ^ B * C d ^ h ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (C_ne_zero.mpr hd))
  rw [rootMultiplicity_mul (mul_ne_zero hXC (cyclotomicProduct_monic K L _).ne_zero),
    rootMultiplicity_mul hXC, hX, ← map_pow, rootMultiplicity_C, zero_add, zero_add,
    rootMultiplicity_cyclotomicProduct he heL hζ]

private theorem allowance_le_height {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows cols : ι → ℤ) (e : ℕ) :
    signedAllowance rows cols e ≤ (coreHeight rows cols : ℤ) := by
  unfold signedAllowance
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (sub_le_self _ (by positivity)))

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Given a common numerator, monic cyclotomic division takes place in the coefficient ring. -/
theorem exists_signedClearedPolynomial_of_commonNumerator [IsAlgClosed K]
    (f : R →+* K) (hf : Function.Injective f) (d Y : R) (hd : f d ≠ 0)
    (rows cols : ι → ℤ) (L B mR mC : ℕ)
    (hrows : ∀ i, -(mR : ℤ) ≤ rows i) (hcols : ∀ j, -(mC : ℤ) ≤ cols j)
    (A : Polynomial R)
    (hA : algebraMap (Polynomial K) (RatFunc K)
        (X ^ B * (C (f d) * universalCyclotomic K L) ^ coreHeight rows cols) *
        rationalDeterminant (f Y / f d) rows cols =
      algebraMap (Polynomial K) (RatFunc K) (A.map f)) :
    ∃ P : Polynomial R,
      algebraMap (Polynomial K) (RatFunc K) (P.map f) =
        RatFunc.X ^ B * RatFunc.C (f d) ^ coreHeight rows cols *
          signedCyclotomic K L (signedAllowance rows cols) *
          rationalDeterminant (f Y / f d) rows cols := by
  let h := coreHeight rows cols
  let allowance := signedAllowance rows cols
  let k := fun e => ((h : ℤ) - allowance e).toNat
  have hbound (e : ℕ) : allowance e ≤ (h : ℤ) := allowance_le_height rows cols e
  let Q : Polynomial K := X ^ B * (C (f d) * universalCyclotomic K L) ^ h
  have hQ : Q ≠ 0 := by
    dsimp [Q]
    rw [mul_pow, universalCyclotomic_pow]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (mul_ne_zero (pow_ne_zero _ (C_ne_zero.mpr hd)) (cyclotomicProduct_monic K L _).ne_zero)
  let extra := cyclotomicProduct R L k
  have hdiv : extra ∣ A := by
    apply (Polynomial.map_dvd_map f hf (cyclotomicProduct_monic R L k)).mp
    change (cyclotomicProduct R L k).map f ∣ A.map f
    rw [map_cyclotomicProduct]
    by_cases hAz : A.map f = 0
    · simp [hAz]
    apply cyclotomicProduct_dvd_of_rootMultiplicity
    intro e he heL ζ hζ
    have hm := rootMultiplicity_fraction_rationalDeterminant he hζ (f Y / f d) rows cols
      mR mC hrows hcols hAz hQ hA
    rw [show Q.rootMultiplicity ζ = h from rootMultiplicity_commonDenominator hd he heL hζ B h]
      at hm
    have hk : (k e : ℤ) ≤ (A.map f).rootMultiplicity ζ := by
      dsimp [k, allowance]
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hbound e))]
      exact hm
    exact_mod_cast hk
  obtain ⟨P, hP⟩ := hdiv
  refine ⟨P, ?_⟩
  let φ := algebraMap (Polynomial K) (RatFunc K)
  have hprod : φ (extra.map f) * signedCyclotomic K L allowance =
      φ (cyclotomicProduct K L fun _ => h) := by
    change φ ((cyclotomicProduct R L k).map f) * _ = _
    rw [map_cyclotomicProduct]
    exact cyclotomicProduct_mul_signed L h allowance hbound
  have hExtra : φ (extra.map f) ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    rw [show extra.map f = cyclotomicProduct K L k from map_cyclotomicProduct f L k]
    exact (cyclotomicProduct_monic K L k).ne_zero
  apply mul_left_cancel₀ hExtra
  change φ (extra.map f) * φ (P.map f) =
    φ (extra.map f) * (RatFunc.X ^ B * RatFunc.C (f d) ^ h *
      signedCyclotomic K L allowance * rationalDeterminant (f Y / f d) rows cols)
  rw [← map_mul, ← Polynomial.map_mul, ← hP, ← hA, mul_pow, universalCyclotomic_pow,
    map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← hprod]
  ac_rfl

omit [CharZero K] in
@[simp] theorem mapRatFunc_signedCyclotomic {E : Type*} [Field E]
    (f : K →+* E) (L : ℕ) (allowance : ℕ → ℤ) :
    mapRatFunc f (signedCyclotomic K L allowance) = signedCyclotomic E L allowance := by
  simp only [signedCyclotomic, map_prod, map_zpow₀, mapRatFunc_algebraMap, map_cyclotomic]

/-- The signed cyclotomic product clears the determinant after multiplication by
the scalar denominator to the core height and the indicated power of the base. -/
theorem exists_signedClearedPolynomial
    (f : R →+* K) (hf : Function.Injective f) (d Y : R) (hd : f d ≠ 0)
    (rows cols : ι → ℤ) (L mR mC : ℕ)
    (hrows : ∀ i, -(mR : ℤ) ≤ rows i) (hcols : ∀ j, -(mC : ℤ) ≤ cols j)
    (hrowsUpper : ∀ i, rows i ≤ (L : ℤ)) (hcolsUpper : ∀ j, cols j ≤ (L : ℤ)) :
    ∃ P : Polynomial R,
      algebraMap (Polynomial K) (RatFunc K) (P.map f) =
        RatFunc.X ^ (Fintype.card ι * (L * max mR mC)) *
          RatFunc.C (f d) ^ coreHeight rows cols *
          signedCyclotomic K L (signedAllowance rows cols) *
          rationalDeterminant (f Y / f d) rows cols := by
  let E := AlgebraicClosure K
  let g : K →+* E := algebraMap K E
  have hg : Function.Injective g := g.injective
  let fE : R →+* E := g.comp f
  have hfE : Function.Injective fE := hg.comp hf
  have hdE : fE d ≠ 0 := by
    change g (f d) ≠ 0
    exact (map_ne_zero g).mpr hd
  obtain ⟨A, hA⟩ :=
    exists_cleared_numerator fE Y d hdE rows cols L mR mC hrows hcols hrowsUpper hcolsUpper
  have hA' : algebraMap (Polynomial E) (RatFunc E)
      (X ^ (Fintype.card ι * (L * max mR mC)) *
        (C (fE d) * universalCyclotomic E L) ^ coreHeight rows cols) *
        rationalDeterminant (fE Y / fE d) rows cols =
      algebraMap (Polynomial E) (RatFunc E) (A.map fE) := by
    simpa only [coefficientImage, RingHom.comp_apply, Polynomial.coe_mapRingHom, map_mul,
      map_pow, map_X, map_C, map_universalCyclotomic, RatFunc.algebraMap_X,
      Nat.mul_comm (L * max mR mC) (Fintype.card ι)] using hA.symm
  obtain ⟨P, hP⟩ := exists_signedClearedPolynomial_of_commonNumerator fE hfE d Y hdE rows cols
    L (Fintype.card ι * (L * max mR mC)) mR mC hrows hcols A hA'
  refine ⟨P, (mapRatFunc g).injective ?_⟩
  simpa only [map_mul, map_pow, mapRatFunc_X, mapRatFunc_C, mapRatFunc_signedCyclotomic,
    mapRatFunc_determinant, map_div₀, mapRatFunc_algebraMap, Polynomial.map_map,
    fE, RingHom.comp_apply] using hP

/-- A bound on the determinant's order at zero suffices to remove the auxiliary
power of the base and the prescribed order from the cleared polynomial. -/
theorem exists_normalizedSignedClearedPolynomial
    (f : R →+* K) (hf : Function.Injective f) (d Y : R) (hd : f d ≠ 0)
    (rows cols : ι → ℤ) (L mR mC : ℕ)
    (hrows : ∀ i, -(mR : ℤ) ≤ rows i) (hcols : ∀ j, -(mC : ℤ) ≤ cols j)
    (hrowsUpper : ∀ i, rows i ≤ (L : ℤ)) (hcolsUpper : ∀ j, cols j ≤ (L : ℤ))
    (N : ℕ) (horder : ((N : ℤ) : WithTop ℤ) ≤
      (rationalAtRoot 0 (rationalDeterminant (f Y / f d) rows cols)).orderTop) :
    ∃ P : Polynomial R,
      RatFunc.X ^ N * algebraMap (Polynomial K) (RatFunc K) (P.map f) =
        RatFunc.C (f d) ^ coreHeight rows cols *
          signedCyclotomic K L (signedAllowance rows cols) *
          rationalDeterminant (f Y / f d) rows cols := by
  obtain ⟨P, hP⟩ := exists_signedClearedPolynomial f hf d Y hd rows cols L mR mC
    hrows hcols hrowsUpper hcolsUpper
  refine exists_polynomial_normalization f hf P (Fintype.card ι * (L * max mR mC)) N _
    (by simpa only [mul_assoc] using hP) ?_
  have hc : (rationalAtRoot 0 (RatFunc.C (f d))).orderTop = 0 := by
    rw [← RatFunc.algebraMap_C]
    exact orderTop_rationalAtRoot_polynomial_of_eval_ne_zero 0 _ (by simpa only [eval_C] using hd)
  have hcp : ((rationalAtRoot 0 (RatFunc.C (f d))) ^ coreHeight rows cols).orderTop = 0 := by
    simpa only [zpow_natCast] using orderTop_zpow_of_orderTop_eq_zero _ hc
      (coreHeight rows cols : ℤ)
  rw [map_mul, map_mul, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, map_pow,
    hcp, orderTop_signedCyclotomic_at_zero, zero_add, zero_add]
  exact horder

theorem fixedGap_index_bounds (n : ℕ) (i : Fin (matrixSize n)) :
    -(borderWidth n : ℤ) ≤ selectedIndex n i ∧
      selectedIndex n i ≤ ((1086 * n - 1 : ℕ) : ℤ) := by
  have hi := i.isLt
  unfold selectedIndex matrixSize height borderWidth at *
  split
  · omega
  · dsimp only
    split <;> omega

private theorem signedAllowance_fixedGap (n e : ℕ) :
    signedAllowance (selectedIndex n) (selectedIndex n) e = signedClearerExponent n e := by
  simp only [signedAllowance, highIndexCount, coreHeight_fixedGap, collisionCount,
    min_self, Nat.cast_add, two_mul, signedClearerExponent, residueClassSize]

/-- The signed clearer for the fixed-gap shape gives an integer polynomial
after removal of the denominator of the scalar parameter and the negative powers of the base. -/
theorem exists_signedClearedPolynomial_fixedGap (n : ℕ) (d c : ℤ) (hd : d ≠ 0) :
    ∃ P : Polynomial ℤ,
      algebraMap (Polynomial K) (RatFunc K) (P.map (Int.castRingHom K)) =
        RatFunc.X ^ (matrixSize n * ((1086 * n - 1) * borderWidth n)) *
          RatFunc.C (d : K) ^ height n *
          signedCyclotomic K (1086 * n - 1) (signedClearerExponent n) *
          rationalDeterminant ((c : K) / (d : K)) (selectedIndex n) (selectedIndex n) := by
  have h := exists_signedClearedPolynomial (Int.castRingHom K) Int.cast_injective d c
    (Int.cast_ne_zero.mpr hd) (selectedIndex n) (selectedIndex n)
    (1086 * n - 1) (borderWidth n) (borderWidth n)
    (fun i => (fixedGap_index_bounds n i).1) (fun i => (fixedGap_index_bounds n i).1)
    (fun i => (fixedGap_index_bounds n i).2) (fun i => (fixedGap_index_bounds n i).2)
  have hallow : signedAllowance (selectedIndex n) (selectedIndex n) = signedClearerExponent n :=
    funext (signedAllowance_fixedGap n)
  simpa only [Int.coe_castRingHom, Fintype.card_fin, max_self, coreHeight_fixedGap,
    hallow] using h

theorem unequalRow_bounds (n : ℕ) (i : Fin (unequalSize n)) :
    -((9 * n : ℕ) : ℤ) ≤ unequalRow n i ∧ unequalRow n i ≤ ((174 * n - 1 : ℕ) : ℤ) := by
  have h : unequalRow n i ∈ Set.range (unequalRow n) := ⟨i, rfl⟩
  rw [range_unequalRow] at h
  rcases h with h | h
  · obtain ⟨hl, hu⟩ := h
    omega
  · obtain ⟨hl, hu⟩ := h
    omega

theorem unequalCol_bounds (n : ℕ) (i : Fin (unequalSize n)) :
    -((8 * n : ℕ) : ℤ) ≤ unequalCol n i ∧ unequalCol n i ≤ ((174 * n - 1 : ℕ) : ℤ) := by
  have h : unequalCol n i ∈ Set.range (unequalCol n) := ⟨i, rfl⟩
  rw [range_unequalCol] at h
  rcases h with h | h
  · obtain ⟨hl, hu⟩ := h
    omega
  · obtain ⟨hl, hu⟩ := h
    omega

/-- The signed clearer for the unequal-border shape used for the stronger range. -/
theorem exists_signedClearedPolynomial_unequal (n : ℕ) (d c : ℤ) (hd : d ≠ 0) :
    ∃ P : Polynomial ℤ,
      algebraMap (Polynomial K) (RatFunc K) (P.map (Int.castRingHom K)) =
        RatFunc.X ^ (unequalSize n * ((174 * n - 1) * (9 * n))) *
          RatFunc.C (d : K) ^ (160 * n) *
          signedCyclotomic K (174 * n - 1) (signedAllowance (unequalRow n) (unequalCol n)) *
          rationalDeterminant ((c : K) / (d : K)) (unequalRow n) (unequalCol n) := by
  have h := exists_signedClearedPolynomial (Int.castRingHom K) Int.cast_injective d c
    (Int.cast_ne_zero.mpr hd) (unequalRow n) (unequalCol n)
    (174 * n - 1) (9 * n) (8 * n)
    (fun i => (unequalRow_bounds n i).1) (fun i => (unequalCol_bounds n i).1)
    (fun i => (unequalRow_bounds n i).2) (fun i => (unequalCol_bounds n i).2)
  simpa only [Int.coe_castRingHom, Fintype.card_fin, coreHeight_unequal,
    max_eq_left (show 8 * n ≤ 9 * n by omega)] using h

end

end LambertGap.RootLocal
