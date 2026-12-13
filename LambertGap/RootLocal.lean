module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-! Power-series coordinates for the Lambert determinant at a nonzero root. -/

namespace LambertGap.RootLocal

noncomputable section

variable {K : Type*} [Field K]

abbrev intoLaurent (K : Type*) [Field K] : PowerSeries K →+* LaurentSeries K :=
  algebraMap (PowerSeries K) (LaurentSeries K)

/-- The base in the coordinate given by its displacement from `ζ`. -/
def base (ζ : K) : PowerSeries K := PowerSeries.C ζ + PowerSeries.X

abbrev uniformizer (K : Type*) [Field K] : LaurentSeries K :=
  intoLaurent K PowerSeries.X

theorem uniformizer_ne_zero : uniformizer K ≠ 0 := by
  intro h
  apply (PowerSeries.X_ne_zero (R := K))
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  change uniformizer K = intoLaurent K 0
  rw [map_zero, h]

@[simp] theorem constantCoeff_base (ζ : K) : PowerSeries.constantCoeff (base ζ) = ζ := by
  simp [base]

theorem isUnit_base {ζ : K} (hz : ζ ≠ 0) : IsUnit (base ζ) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using (isUnit_iff_ne_zero.mpr hz))

theorem intoLaurent_base_ne_zero {ζ : K} (hz : ζ ≠ 0) :
    intoLaurent K (base ζ) ≠ 0 :=
  (isUnit_base hz).map (intoLaurent K) |>.ne_zero

/-- Negative powers of the base are regular because the root is nonzero. -/
def baseUnit {ζ : K} (hz : ζ ≠ 0) : (PowerSeries K)ˣ := (isUnit_base hz).unit

@[simp] theorem coe_baseUnit {ζ : K} (hz : ζ ≠ 0) :
    (baseUnit hz : PowerSeries K) = base ζ := (isUnit_base hz).unit_spec

private theorem map_unit_zpow {R F : Type*} [CommRing R] [Field F]
    (φ : R →+* F) (u : Rˣ) (a : ℤ) :
    φ (↑(u ^ a) : R) = (φ (u : R)) ^ a := by
  change (↑(Units.map φ.toMonoidHom (u ^ a)) : F) =
    (↑(Units.map φ.toMonoidHom u) : F) ^ a
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

@[simp] theorem intoLaurent_baseUnit_zpow {ζ : K} (hz : ζ ≠ 0) (a : ℤ) :
    intoLaurent K (↑(baseUnit hz ^ a) : PowerSeries K) =
      (intoLaurent K (base ζ)) ^ a := by
  rw [map_unit_zpow, coe_baseUnit]

@[simp] theorem constantCoeff_baseUnit_zpow {ζ : K} (hz : ζ ≠ 0) (a : ℤ) :
    PowerSeries.constantCoeff (↑(baseUnit hz ^ a) : PowerSeries K) = ζ ^ a := by
  rw [map_unit_zpow, coe_baseUnit, constantCoeff_base]

/-- Equal residues give the actual local divisibility of the geometric nodes. -/
theorem X_dvd_baseUnit_zpow_sub {ζ : K} {e : ℕ} (hζ : IsPrimitiveRoot ζ e)
    (hz : ζ ≠ 0) {i j : ℤ} (hij : i ≡ j [ZMOD (e : ℤ)]) :
    (PowerSeries.X : PowerSeries K) ∣
      (↑(baseUnit hz ^ j) : PowerSeries K) - (↑(baseUnit hz ^ i) : PowerSeries K) := by
  have hpow := (hζ.zpow_eq_one_iff_dvd (j - i)).mpr (Int.modEq_iff_dvd.mp hij)
  rw [zpow_sub₀ hz] at hpow
  have heq := (div_eq_one_iff_eq (zpow_ne_zero i hz)).mp hpow
  simp [PowerSeries.X_dvd_iff, heq]

variable [CharZero K]

/-- Multiplication by the displacement clears every possible core pole. -/
theorem exists_mul_denominator_eq_X {ζ : K} (hz : ζ ≠ 0) {k : ℕ} (hk : 0 < k) :
    ∃ q : PowerSeries K, (1 - base ζ ^ k) * q = PowerSeries.X := by
  let d : PowerSeries K := 1 - base ζ ^ k
  change ∃ q : PowerSeries K, d * q = PowerSeries.X
  by_cases hd : PowerSeries.constantCoeff d = 0
  · obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr hd
    have hcoeff : PowerSeries.coeff 1 d = -(k : K) * ζ ^ (k - 1) := by
      simp [d, PowerSeries.coeff_one_pow, base]
    have hv0 : PowerSeries.constantCoeff v ≠ 0 := by
      have hnonzero : PowerSeries.coeff 1 d ≠ 0 := by
        rw [hcoeff]
        exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hk.ne')) (pow_ne_zero _ hz)
      rw [hv, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff] at hnonzero
      exact hnonzero
    let u := (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hv0)).unit
    have hu : (u : PowerSeries K) = v := IsUnit.unit_spec _
    refine ⟨↑u⁻¹, ?_⟩
    rw [hv, ← hu, mul_assoc, Units.mul_inv, mul_one]
  · let u := (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hd)).unit
    have hu : (u : PowerSeries K) = d := IsUnit.unit_spec _
    refine ⟨(↑(u⁻¹) : PowerSeries K) * PowerSeries.X, ?_⟩
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- A regular value representing `X / (1 - (ζ + X)^k)` in the Laurent field. -/
def scaledReciprocal {ζ : K} (hz : ζ ≠ 0) (k : ℕ) : PowerSeries K :=
  if hk : 0 < k then (exists_mul_denominator_eq_X hz hk).choose else 0

theorem denominator_mul_scaledReciprocal {ζ : K} (hz : ζ ≠ 0) {k : ℕ} (hk : 0 < k) :
    (1 - base ζ ^ k) * scaledReciprocal hz k = PowerSeries.X := by
  rw [scaledReciprocal, dite_eq_left hk]
  exact (exists_mul_denominator_eq_X hz hk).choose_spec

private theorem intoLaurent_denominator_mul {ζ : K} (hz : ζ ≠ 0) {k : ℕ} (hk : 0 < k) :
    (1 - (intoLaurent K (base ζ)) ^ k) * intoLaurent K (scaledReciprocal hz k) =
      uniformizer K := by
  simpa only [map_mul, map_sub, map_one, map_pow] using
    congrArg (intoLaurent K) (denominator_mul_scaledReciprocal hz hk)

theorem one_sub_base_pow_ne_zero {ζ : K} (hz : ζ ≠ 0) {k : ℕ} (hk : 0 < k) :
    1 - (intoLaurent K (base ζ)) ^ k ≠ 0 := by
  intro hzero
  have h := intoLaurent_denominator_mul hz hk
  rw [hzero, zero_mul] at h
  exact uniformizer_ne_zero h.symm

theorem intoLaurent_scaledReciprocal {ζ : K} (hz : ζ ≠ 0) {k : ℕ} (hk : 0 < k) :
    intoLaurent K (scaledReciprocal hz k) =
      uniformizer K / (1 - (intoLaurent K (base ζ)) ^ k) := by
  exact (eq_div_iff (one_sub_base_pow_ne_zero hz hk)).mpr
    (by rw [mul_comm]; exact intoLaurent_denominator_mul hz hk)

end

end LambertGap.RootLocal
