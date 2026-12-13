module

public import LambertGap.SignedClearing
public import Mathlib.FieldTheory.RatFunc.Degree

@[expose] public section

/-! Bounds for the degree of the Laurent determinant and the normalized polynomial. -/
namespace LambertGap.RootLocal

open scoped BigOperators
open Polynomial

variable {K : Type*} [Field K]

private theorem intDegree_pow {x : RatFunc K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

private theorem intDegree_zpow {x : RatFunc K} (hx : x ≠ 0) (n : ℤ) :
    (x ^ n).intDegree = n * x.intDegree := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using intDegree_pow hx n
  | negSucc n =>
    rw [zpow_negSucc, RatFunc.intDegree_inv, intDegree_pow hx, Int.negSucc_eq]
    push_cast
    ring

private theorem one_sub_X_pow (k : ℕ) (hk : 0 < k) :
    (1 - (RatFunc.X : RatFunc K)^k ≠ 0) ∧ (1 - (RatFunc.X : RatFunc K)^k).intDegree = k := by
  let Q : K[X] := Polynomial.X^k - 1
  have hdeg : Q.natDegree = k := by
    have hlt : (1 : K[X]).natDegree < (Polynomial.X^k : K[X]).natDegree := by simpa using hk
    unfold Q
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hQ : Q ≠ 0 := by
    intro he
    rw [he, Polynomial.natDegree_zero] at hdeg
    omega
  have he : 1 - (RatFunc.X : RatFunc K)^k = -(algebraMap K[X] (RatFunc K) Q) := by
    simp [Q, RatFunc.algebraMap_X]
  rw [he]
  exact ⟨neg_ne_zero.mpr (RatFunc.algebraMap_ne_zero hQ), by
    rw [RatFunc.intDegree_neg, RatFunc.intDegree_polynomial, hdeg]⟩

/-- Include zero in every degree bound, including negative bounds. -/
private def degreeAtMost (K : Type*) [Field K] (d : ℤ) : AddSubmonoid (RatFunc K) where
  carrier := {x | x = 0 ∨ x.intDegree ≤ d}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    change x = 0 ∨ x.intDegree ≤ d at hx
    change y = 0 ∨ y.intDegree ≤ d at hy
    change x + y = 0 ∨ (x + y).intDegree ≤ d
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    rcases hx with rfl | hx
    · simpa using hy
    rcases hy with rfl | hy
    · simpa using Or.inr hx
    by_cases hy0 : y = 0
    · simpa [hy0] using Or.inr hx
    exact Or.inr ((RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy))

private theorem degreeAtMost_mul {x y : RatFunc K} {a b : ℤ}
    (hx : x ∈ degreeAtMost K a) (hy : y ∈ degreeAtMost K b) :
    x * y ∈ degreeAtMost K (a + b) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  change x = 0 ∨ x.intDegree ≤ a at hx
  change y = 0 ∨ y.intDegree ≤ b at hy
  right
  rw [RatFunc.intDegree_mul hx0 hy0]
  exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0)

private theorem degreeAtMost_mono {x : RatFunc K} {a b : ℤ} (h : a ≤ b)
    (hx : x ∈ degreeAtMost K a) : x ∈ degreeAtMost K b :=
  hx.imp_right (fun hx => hx.trans h)

private theorem degreeAtMost_X_pow (K : Type*) [Field K] (n : ℕ) :
    (RatFunc.X : RatFunc K) ^ n ∈ degreeAtMost K n :=
  Or.inr (by rw [intDegree_pow RatFunc.X_ne_zero, RatFunc.intDegree_X, mul_one])

private theorem degreeAtMost_inv_one_sub_X_pow (K : Type*) [Field K] (k : ℕ) (hk : 0 < k) :
    (1 - (RatFunc.X : RatFunc K) ^ k)⁻¹ ∈ degreeAtMost K 0 := by
  right
  rw [RatFunc.intDegree_inv, (one_sub_X_pow k hk).2]
  omega

private theorem degreeAtMost_coreEntry (Y : K) (s t : ℕ) :
    coreEntry RatFunc.X (RatFunc.C Y) s t ∈ degreeAtMost K ((s : ℤ) * t) := by
  unfold coreEntry
  apply (degreeAtMost K _).add_mem
  · rw [← add_zero ((s : ℤ) * t), ← Nat.cast_mul]
    apply degreeAtMost_mul (degreeAtMost_X_pow K _)
    apply (degreeAtMost K 0).add_mem
    · exact Or.inr (by simp)
    apply (degreeAtMost K 0).sum_mem
    intro l _
    rw [one_div]
    exact degreeAtMost_inv_one_sub_X_pow K _ (by omega)
  · apply (degreeAtMost K _).sum_mem
    intro j hj
    rw [div_eq_mul_inv]
    have hjt := Finset.mem_range.mp hj
    refine degreeAtMost_mono ?_
      (degreeAtMost_mul (degreeAtMost_X_pow K _) (degreeAtMost_inv_one_sub_X_pow K _ (by omega)))
    rw [add_zero, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hjt.le) (Int.natCast_nonneg s)

private theorem degreeAtMost_borderedEntry (Y : K) (s t : ℤ) :
    borderedEntry RatFunc.X (RatFunc.C Y) s t ∈ degreeAtMost K (s * t) := by
  have hmono : (RatFunc.X : RatFunc K) ^ (s * t) ∈ degreeAtMost K (s * t) :=
    Or.inr (by rw [intDegree_zpow RatFunc.X_ne_zero, RatFunc.intDegree_X, mul_one])
  unfold borderedEntry
  split
  · split
    · exact (degreeAtMost K _).zero_mem
    · exact hmono
  next hs =>
    split
    · exact hmono
    next ht =>
      simpa only [Int.toNat_of_nonneg (not_lt.mp hs), Int.toNat_of_nonneg (not_lt.mp ht)] using
        degreeAtMost_coreEntry Y s.toNat t.toNat

private theorem degreeAtMost_prod {ι : Type*} (s : Finset ι)
    (f : ι → RatFunc K) (w : ι → ℤ) (h : ∀ i ∈ s, f i ∈ degreeAtMost K (w i)) :
    (∏ i ∈ s, f i) ∈ degreeAtMost K (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inr (by simp)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact degreeAtMost_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- It suffices to bound the total label product in permutations avoiding the zero corner. -/
theorem intDegree_rationalDeterminant_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : K) (rows cols : ι → ℤ) (B : ℤ) (hne : rationalDeterminant Y rows cols ≠ 0)
    (hB : ∀ σ : Equiv.Perm ι, (∀ j, ¬(rows (σ j) < 0 ∧ cols j < 0)) →
      ∑ j, rows (σ j) * cols j ≤ B) :
    (rationalDeterminant Y rows cols).intDegree ≤ B := by
  have hm : rationalDeterminant Y rows cols ∈ degreeAtMost K B := by
    unfold rationalDeterminant
    rw [Matrix.det_apply']
    apply (degreeAtMost K B).sum_mem
    intro σ _
    by_cases hh : ∀ j, ¬(rows (σ j) < 0 ∧ cols j < 0)
    · have hprod := degreeAtMost_mono (hB σ hh)
        (degreeAtMost_prod Finset.univ
          (fun j => borderedEntry RatFunc.X (RatFunc.C Y) (rows (σ j)) (cols j))
          (fun j => rows (σ j) * cols j)
          (fun j _ => degreeAtMost_borderedEntry Y (rows (σ j)) (cols j)))
      rw [← zero_add B]
      apply degreeAtMost_mul _ hprod
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h])
    · push Not at hh
      obtain ⟨j, hjr, hjc⟩ := hh
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.of_apply, borderedEntry, hjr, hjc]),
        mul_zero]
      exact (degreeAtMost K B).zero_mem
  exact hm.resolve_left hne

theorem signedCyclotomic_ne_zero (L : ℕ) (allowance : ℕ → ℤ) :
    signedCyclotomic K L allowance ≠ 0 := by
  unfold signedCyclotomic
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (cyclotomic_ne_zero _ _))

/-- The degree adds the signed totient weights, including reciprocal factors. -/
theorem intDegree_signedCyclotomic (L : ℕ) (allowance : ℕ → ℤ) :
    (signedCyclotomic K L allowance).intDegree =
      ∑ i ∈ Finset.range L, (i + 1).totient * allowance (i + 1) := by
  induction L with
  | zero => simp [signedCyclotomic]
  | succ L ih =>
    rw [show signedCyclotomic K (L + 1) allowance =
        signedCyclotomic K L allowance * (algebraMap K[X] (RatFunc K)
          (cyclotomic (L + 1) K)) ^ allowance (L + 1) by
      simp only [signedCyclotomic, Finset.prod_range_succ],
      RatFunc.intDegree_mul (signedCyclotomic_ne_zero _ _)
        (zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (cyclotomic_ne_zero _ _))),
      ih, Finset.sum_range_succ, intDegree_zpow (RatFunc.algebraMap_ne_zero (cyclotomic_ne_zero _ _)),
      RatFunc.intDegree_polynomial, natDegree_cyclotomic, mul_comm (allowance (L + 1))]

variable [CharZero K]

/-- Degree identity for the polynomial obtained after signed clearing and normalization. -/
theorem natDegree_of_normalized_identity (P : ℤ[X]) (n h L : ℕ)
    (d : K) (hd : d ≠ 0) (allowance : ℕ → ℤ) (F : RatFunc K) (hF : F ≠ 0)
    (hP : RatFunc.X ^ n * algebraMap K[X] (RatFunc K) (P.map (Int.castRingHom K)) =
      RatFunc.C d ^ h * signedCyclotomic K L allowance * F) :
    (P.natDegree : ℤ) + n = (signedCyclotomic K L allowance).intDegree + F.intDegree := by
  have hd' : RatFunc.C d ≠ 0 := by simpa using hd
  have hp : algebraMap K[X] (RatFunc K) (P.map (Int.castRingHom K)) ≠ 0 := by
    intro he
    rw [he, mul_zero] at hP
    exact (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ hd') (signedCyclotomic_ne_zero _ _)) hF) hP.symm
  have he := congrArg RatFunc.intDegree hP
  rw [RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) hp,
    intDegree_pow RatFunc.X_ne_zero, RatFunc.intDegree_X, mul_one, RatFunc.intDegree_polynomial,
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := K)),
    RatFunc.intDegree_mul (mul_ne_zero (pow_ne_zero _ hd') (signedCyclotomic_ne_zero _ _)) hF,
    RatFunc.intDegree_mul (pow_ne_zero _ hd') (signedCyclotomic_ne_zero _ _),
    intDegree_pow hd', RatFunc.intDegree_C, mul_zero, zero_add, add_comm (n : ℤ)] at he
  exact he

end LambertGap.RootLocal
