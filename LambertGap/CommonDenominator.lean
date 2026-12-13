module

public import LambertGap.RationalLocal
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

@[expose] public section

/-! An explicit common denominator for the bordered Lambert determinant. -/

namespace LambertGap.RootLocal

open scoped BigOperators

noncomputable section

variable {R K : Type*} [CommRing R] [Field K]

/-- One copy of each cyclotomic polynomial up to the largest core index. -/
def universalCyclotomic (R : Type*) [CommRing R] (L : ℕ) : Polynomial R :=
  ∏ i ∈ Finset.range L, Polynomial.cyclotomic (i+1) R

theorem one_sub_pow_dvd_universal (L k : ℕ) (hk : 0 < k) (hkL : k ≤ L) :
    (1 - Polynomial.X ^ k : Polynomial R) ∣ universalCyclotomic R L := by
  have h := Finset.prod_dvd_prod_of_subset k.divisors (Finset.range (L+1))
    (fun i => Polynomial.cyclotomic i R) (by
      intro i hi
      exact Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega : 0 < k) (Nat.dvd_of_mem_divisors hi); omega))
  rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk,
    Finset.prod_range_succ'] at h
  simpa only [universalCyclotomic, Polynomial.cyclotomic_zero, mul_one, neg_sub] using h.neg_left

/-- Map integral polynomial coefficients into the rational function field. -/
def coefficientImage (f : R →+* K) : Polynomial R →+* RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.mapRingHom f)

@[simp] theorem coefficientImage_X (f : R →+* K) :
    coefficientImage f Polynomial.X = RatFunc.X := by simp [coefficientImage]
@[simp] theorem coefficientImage_C (f : R →+* K) (a : R) :
    coefficientImage f (Polynomial.C a) = RatFunc.C (f a) := by simp [coefficientImage]

private theorem one_sub_X_pow_ne_zero {k : ℕ} (hk : 0 < k) :
    (1 - (RatFunc.X : RatFunc K) ^ k) ≠ 0 := by
  have h : (1 - (Polynomial.X : Polynomial K)^k) ≠ 0 := by
    intro he
    have := congrArg (fun p : Polynomial K => p.coeff 0) he
    simp [Polynomial.coeff_X_pow, Ne.symm (Nat.ne_of_gt hk)] at this
  simpa using RatFunc.algebraMap_ne_zero h

theorem cyclotomic_div_mem (f : R →+* K) (L k : ℕ) (hk : 0 < k) (hkL : k ≤ L) :
    coefficientImage f (universalCyclotomic R L) / (1 - RatFunc.X ^ k) ∈
      (coefficientImage f).range := by
  obtain ⟨q, hq⟩ := one_sub_pow_dvd_universal (R := R) L k hk hkL
  refine ⟨q, ?_⟩
  rw [hq, map_mul, map_sub, map_one, map_pow, coefficientImage_X]
  field_simp [one_sub_X_pow_ne_zero hk]

private theorem scaled_core_mem (f : R →+* K) (Y d : R) (hd : f d ≠ 0)
    (L s t : ℕ) (hs : s ≤ L) (ht : t ≤ L) :
    coefficientImage f (Polynomial.C d * universalCyclotomic R L) *
      coreEntry RatFunc.X (RatFunc.C (f Y / f d)) s t ∈ (coefficientImage f).range := by
  let g := coefficientImage f
  let S := g.range
  have hx : (RatFunc.X : RatFunc K) ∈ S := ⟨Polynomial.X, coefficientImage_X f⟩
  have hd' : RatFunc.C (f d) ≠ 0 := by simpa using RatFunc.C_injective.ne hd
  have hc : g (universalCyclotomic R L) ∈ S := ⟨_, rfl⟩
  have hy : g (Polynomial.C d * universalCyclotomic R L) * RatFunc.C (f Y / f d) ∈ S := by
    have he : g (Polynomial.C d * universalCyclotomic R L) * RatFunc.C (f Y / f d) =
        g (universalCyclotomic R L * Polynomial.C Y) := by
      simp only [map_mul, coefficientImage_C, map_div₀, g]
      field_simp [hd']
    rw [he]
    exact ⟨_, rfl⟩
  have hdiv (k : ℕ) (hk : 0 < k) (hkL : k ≤ L) :
      g (Polynomial.C d * universalCyclotomic R L) / (1 - RatFunc.X ^ k) ∈ S := by
    rw [map_mul, mul_div_assoc]
    exact S.mul_mem ⟨_, rfl⟩ (cyclotomic_div_mem f L k hk hkL)
  have he : g (Polynomial.C d * universalCyclotomic R L) *
      coreEntry RatFunc.X (RatFunc.C (f Y / f d)) s t =
      RatFunc.X ^ (s*t) * (g (Polynomial.C d * universalCyclotomic R L) *
        RatFunc.C (f Y / f d) + ∑ l ∈ Finset.range s,
          g (Polynomial.C d * universalCyclotomic R L) / (1 - RatFunc.X ^ (l+1))) +
        ∑ j ∈ Finset.range t, RatFunc.X ^ (s*j) *
          (g (Polynomial.C d * universalCyclotomic R L) / (1 - RatFunc.X ^ (t-j))) := by
    simp only [coreEntry, mul_add, Finset.mul_sum, div_eq_mul_inv, one_mul]
    ring
  rw [he]
  apply S.add_mem
  · apply S.mul_mem (S.pow_mem hx _)
    apply S.add_mem hy
    apply S.sum_mem
    intro l hl
    exact hdiv _ (by omega) (by have := Finset.mem_range.mp hl; omega)
  · apply S.sum_mem
    intro j hj
    apply S.mul_mem (S.pow_mem hx _)
    exact hdiv _ (by have := Finset.mem_range.mp hj; omega) (by omega)

private theorem shifted_zpow_mem (f : R →+* K) (b : ℕ) (a : ℤ) (ha : -(b : ℤ) ≤ a) :
    (RatFunc.X : RatFunc K)^b * RatFunc.X^a ∈ (coefficientImage f).range := by
  have he : (RatFunc.X : RatFunc K)^b * RatFunc.X^a = RatFunc.X ^ (b+a).toNat := by
    rw [← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero, ← zpow_natCast]
    congr 1
    omega
  rw [he]
  exact ⟨Polynomial.X ^ (b+a).toNat, by simp⟩

private theorem shifted_scaled_entry_mem (f : R →+* K) (Y d : R) (hd : f d ≠ 0)
    (L b : ℕ) (s t : ℤ) (hs : s ≤ L) (ht : t ≤ L)
    (hst : -(b : ℤ) ≤ s*t) :
    (RatFunc.X : RatFunc K)^b * scaledCoreEntry RatFunc.X (RatFunc.C (f Y / f d))
      (coefficientImage f (Polynomial.C d * universalCyclotomic R L)) s t ∈
      (coefficientImage f).range := by
  by_cases hsn : s < 0 <;> by_cases htn : t < 0
  · simp [scaledCoreEntry, borderedEntry, hsn, htn, not_le_of_gt hsn]
  · simpa [scaledCoreEntry, borderedEntry, hsn, htn, not_le_of_gt hsn] using
      shifted_zpow_mem f b (s*t) hst
  · simpa [scaledCoreEntry, borderedEntry, hsn, htn, not_le_of_gt htn] using
      shifted_zpow_mem f b (s*t) hst
  · simp only [scaledCoreEntry, le_of_not_gt hsn, le_of_not_gt htn, and_self, ite_true]
    apply (coefficientImage f).range.mul_mem
    · exact ⟨Polynomial.X ^ b, by simp⟩
    · exact scaled_core_mem f Y d hd L s.toNat t.toNat (by omega) (by omega)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_cleared_numerator_of_product_bound (f : R →+* K) (Y d : R) (hd : f d ≠ 0)
    (rows cols : ι → ℤ) (L b : ℕ)
    (hrows : ∀ i, rows i ≤ L) (hcols : ∀ j, cols j ≤ L)
    (hprod : ∀ i j, -(b : ℤ) ≤ rows i * cols j) :
    ∃ A : Polynomial R, coefficientImage f A =
      RatFunc.X ^ (b * Fintype.card ι) *
      coefficientImage f (Polynomial.C d * universalCyclotomic R L) ^ coreHeight rows cols *
      rationalDeterminant (f Y / f d) rows cols := by
  classical
  have hentries := fun i j => shifted_scaled_entry_mem f Y d hd L b (rows i) (cols j)
    (hrows i) (hcols j) (hprod i j)
  choose A hA using hentries
  refine ⟨(Matrix.of A).det, ?_⟩
  rw [RingHom.map_det]
  have hm : (coefficientImage f).mapMatrix (Matrix.of A) =
      ((RatFunc.X : RatFunc K) ^ b) • (Matrix.of fun i j =>
        scaledCoreEntry RatFunc.X (RatFunc.C (f Y / f d))
          (coefficientImage f (Polynomial.C d * universalCyclotomic R L)) (rows i) (cols j)) := by
    ext i j
    exact hA i j
  rw [hm, Matrix.det_smul, det_scaledCoreEntries, ← pow_mul]
  simp only [coreHeight, rationalDeterminant, mul_assoc]
/-- Bounded row and column labels give an explicit monomial for the geometric
border and exactly one denominator factor per core entry. -/
theorem exists_cleared_numerator (f : R →+* K) (Y d : R) (hd : f d ≠ 0)
    (rows cols : ι → ℤ) (L mR mC : ℕ)
    (hrowsLo : ∀ i, -(mR : ℤ) ≤ rows i) (hcolsLo : ∀ j, -(mC : ℤ) ≤ cols j)
    (hrowsHi : ∀ i, rows i ≤ L) (hcolsHi : ∀ j, cols j ≤ L) :
    ∃ A : Polynomial R, coefficientImage f A =
      RatFunc.X ^ (L * max mR mC * Fintype.card ι) *
      coefficientImage f (Polynomial.C d * universalCyclotomic R L) ^ coreHeight rows cols *
      rationalDeterminant (f Y / f d) rows cols := by
  apply exists_cleared_numerator_of_product_bound f Y d hd rows cols L (L * max mR mC)
    hrowsHi hcolsHi
  intro i j
  have hr := hrowsLo i
  have hc := hcolsLo j
  have hr' := hrowsHi i
  have hc' := hcolsHi j
  have hmR : (mR : ℤ) ≤ max mR mC := by exact_mod_cast le_max_left mR mC
  have hmC : (mC : ℤ) ≤ max mR mC := by exact_mod_cast le_max_right mR mC
  simp only [Nat.cast_mul]
  by_cases hs : 0 ≤ rows i <;> by_cases ht : 0 ≤ cols j
  · nlinarith [mul_nonneg hs ht, show (0 : ℤ) ≤ L * (max mR mC : ℕ) by positivity]
  · have h := mul_le_mul_of_nonneg_left (show -cols j ≤ (max mR mC : ℕ) by omega) hs
    have h' := mul_le_mul_of_nonneg_right hr' (show (0 : ℤ) ≤ (max mR mC : ℕ) by positivity)
    nlinarith
  · have h := mul_le_mul_of_nonneg_right (show -rows i ≤ (max mR mC : ℕ) by omega) ht
    have h' := mul_le_mul_of_nonneg_left hc' (show (0 : ℤ) ≤ (max mR mC : ℕ) by positivity)
    nlinarith
  · have := mul_nonneg_of_nonpos_of_nonpos (by omega : rows i ≤ 0) (by omega : cols j ≤ 0)
    nlinarith [show (0 : ℤ) ≤ L * (max mR mC : ℕ) by positivity]

end
end LambertGap.RootLocal

