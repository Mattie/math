module

public import LambertGap.RationalLocal
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Ideal.Quotient.Defs

@[expose] public section

/-! Finite geometric truncation preserves the triangular determinant at the origin. -/
namespace LambertGap.Origin

open scoped BigOperators
open RootLocal

noncomputable section

variable {ι : Type*}

/-- Truncate each nonzero entry of the triangular geometric matrix after `b` terms. -/
def triangularFinite (K : Type*) [Field K] (src dst : ι → ℕ) (b : ℕ) :
    Matrix ι ι (Polynomial K) :=
  Matrix.of fun i j =>
    if src i < dst j then
      ∑ m ∈ Finset.range b, Polynomial.X ^ (m * (dst j - src i))
    else 0

/-- The triangular matrix with the full geometric reciprocals. -/
def triangularRational (K : Type*) [Field K] (src dst : ι → ℕ) :
    Matrix ι ι (RatFunc K) :=
  Matrix.of fun i j =>
    if src i < dst j then 1 / (1 - RatFunc.X ^ (dst j - src i)) else 0

variable {K : Type*} [Field K]

private def denominatorUnit (K : Type*) [Field K] {k : ℕ} (hk : 0 < k) : (PowerSeries K)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hk.ne'] :
    IsUnit (PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries K) ^ k)))).unit

@[simp] private theorem coe_denominatorUnit {k : ℕ} (hk : 0 < k) :
    (denominatorUnit K hk : PowerSeries K) = 1 - (PowerSeries.X : PowerSeries K) ^ k :=
  IsUnit.unit_spec _

private def triangularSeries (K : Type*) [Field K] (src dst : ι → ℕ) :
    Matrix ι ι (PowerSeries K) :=
  Matrix.of fun i j =>
    if h : src i < dst j then ↑((denominatorUnit K (Nat.sub_pos_of_lt h))⁻¹) else 0

private theorem intoLaurent_inv_denominatorUnit {k : ℕ} (hk : 0 < k) :
    intoLaurent K (↑((denominatorUnit K hk)⁻¹) : PowerSeries K) =
      1 / (1 - (uniformizer K) ^ k) := by
  let u := denominatorUnit K hk
  have hden : intoLaurent K (u : PowerSeries K) = 1 - (uniformizer K) ^ k := by
    rw [show (u : PowerSeries K) = _ from coe_denominatorUnit hk, map_sub, map_one, map_pow]
  have hnonzero := (u.isUnit.map (intoLaurent K)).ne_zero
  rw [← hden, eq_div_iff hnonzero, ← map_mul, Units.inv_mul, map_one]

private theorem map_triangularRational [Fintype ι] [DecidableEq ι] (src dst : ι → ℕ) :
    (rationalAtRoot 0).mapMatrix (triangularRational K src dst) =
      (intoLaurent K).mapMatrix (triangularSeries K src dst) := by
  ext i j
  by_cases h : src i < dst j
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, triangularRational, triangularSeries,
      Matrix.of_apply, ite_eq_left h, dite_eq_left h, map_div₀, map_one, map_sub, map_pow,
      rationalAtRoot_X, base, map_zero, zero_add, intoLaurent_inv_denominatorUnit]
  · simp [RingHom.mapMatrix_apply, triangularRational, triangularSeries, h]

private theorem polynomialAtZero_X :
    polynomialAtRoot (0 : K) Polynomial.X = PowerSeries.X := by
  simp [polynomialAtRoot, base]

private theorem cut_inv_denominatorUnit {k : ℕ} (hk : 0 < k) (N : ℕ) :
    let I : Ideal (PowerSeries K) := Ideal.span {(PowerSeries.X : PowerSeries K) ^ N}
    let cut := Ideal.Quotient.mk I
    cut (↑((denominatorUnit K hk)⁻¹) : PowerSeries K) =
      cut (∑ m ∈ Finset.range N, (PowerSeries.X : PowerSeries K) ^ (m * k)) := by
  intro I cut
  let u := denominatorUnit K hk
  apply (u.isUnit.map cut).mul_left_cancel
  rw [← map_mul, ← map_mul, Units.mul_inv, show (u : PowerSeries K) = _ from
    coe_denominatorUnit hk]
  have hsum (m : ℕ) : (PowerSeries.X : PowerSeries K) ^ (m * k) =
      ((PowerSeries.X : PowerSeries K) ^ k) ^ m := by rw [← pow_mul, Nat.mul_comm]
  simp only [hsum, mul_neg_geom_sum, map_sub]
  have htail : cut (((PowerSeries.X : PowerSeries K) ^ k) ^ N) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    rw [← pow_mul]
    exact pow_dvd_pow _ (by simpa using Nat.mul_le_mul_right N (Nat.succ_le_of_lt hk))
  rw [htail, sub_zero]

variable [Fintype ι] [DecidableEq ι]

/-- A cutoff at `N` terms suffices to transfer divisibility by `X^N` to the
Laurent order of the full triangular determinant. -/
theorem orderTop_triangularRational_of_dvd (K : Type*) [Field K] (src dst : ι → ℕ)
    (N : ℕ) (hdiv : (Polynomial.X : Polynomial K) ^ N ∣ (triangularFinite K src dst N).det) :
    ((N : ℤ) : WithTop ℤ) ≤ (rationalAtRoot 0 (triangularRational K src dst).det).orderTop := by
  let I : Ideal (PowerSeries K) := Ideal.span {(PowerSeries.X : PowerSeries K) ^ N}
  let cut := Ideal.Quotient.mk I
  let M := triangularSeries K src dst
  have hentries : cut.mapMatrix M =
      (cut.comp (polynomialAtRoot 0)).mapMatrix (triangularFinite K src dst N) := by
    ext i j
    by_cases h : src i < dst j
    · simpa [RingHom.mapMatrix_apply, M, triangularSeries, triangularFinite, h,
        map_sum, polynomialAtZero_X] using
        (cut_inv_denominatorUnit (K := K) (Nat.sub_pos_of_lt h) N)
    · simp [RingHom.mapMatrix_apply, M, triangularSeries, triangularFinite, h]
  have hfinite : cut (polynomialAtRoot 0 (triangularFinite K src dst N).det) = 0 := by
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, map_mul, map_pow, polynomialAtZero_X]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  have hdet : cut M.det = 0 := by
    rw [RingHom.map_det, hentries, ← RingHom.map_det]
    exact hfinite
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hdet)
  rw [RingHom.map_det, map_triangularRational, ← RingHom.map_det]
  have hclear : Clears (-(N : ℤ)) (intoLaurent K M.det) := by
    refine ⟨q, ?_⟩
    change intoLaurent K q = uniformizer K ^ (-(N : ℤ)) * intoLaurent K M.det
    rw [hq, map_mul, map_pow, zpow_neg, zpow_natCast, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ uniformizer_ne_zero), one_mul]
  simpa only [neg_neg] using (clears_iff_le_orderTop _ _).mp hclear

end

end LambertGap.Origin
