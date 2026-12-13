module

public import LambertGap.LocalHighIndex
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

/-! The Laurent expansion and root multiplicities of the rational determinant. -/

namespace LambertGap.RootLocal

open scoped Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- Substitute `ζ + X` into a polynomial. -/
def polynomialAtRoot (ζ : K) : Polynomial K →+* PowerSeries K :=
  Polynomial.eval₂RingHom PowerSeries.C (base ζ)

private theorem constantCoeff_polynomialAtRoot (ζ : K) (P : Polynomial K) :
    PowerSeries.constantCoeff (polynomialAtRoot ζ P) = P.eval ζ := by
  change PowerSeries.constantCoeff (P.eval₂ PowerSeries.C (base ζ)) = _
  rw [Polynomial.hom_eval₂, constantCoeff_base]
  have h : (PowerSeries.constantCoeff (R := K)).comp PowerSeries.C = RingHom.id K := by
    ext c
    exact PowerSeries.constantCoeff_C c
  rw [h]
  rfl

/-- The first nonzero coefficient after translating a polynomial occurs at its
root multiplicity. -/
theorem orderTop_polynomialAtRoot (ζ : K) {P : Polynomial K} (hP : P ≠ 0) :
    (intoLaurent K (polynomialAtRoot ζ P)).orderTop = ((P.rootMultiplicity ζ : ℤ) : WithTop ℤ) := by
  let q := P /ₘ (Polynomial.X - Polynomial.C ζ) ^ P.rootMultiplicity ζ
  have hfactor : (Polynomial.X - Polynomial.C ζ) ^ P.rootMultiplicity ζ * q = P :=
    Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P ζ
  have hX : polynomialAtRoot ζ (Polynomial.X - Polynomial.C ζ) = PowerSeries.X := by
    simp [polynomialAtRoot, base]
  have hq : (intoLaurent K (polynomialAtRoot ζ q)).coeff 0 ≠ 0 := by
    change (HahnSeries.ofPowerSeries ℤ K (polynomialAtRoot ζ q)).coeff ((0 : ℕ) : ℤ) ≠ 0
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_polynomialAtRoot]
    exact Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero ζ hP
  have hregular : Clears 0 (intoLaurent K (polynomialAtRoot ζ q)) := by
    simpa only [Clears, zpow_zero, one_mul] using
      (show intoLaurent K (polynomialAtRoot ζ q) ∈ (intoLaurent K).range from ⟨_, rfl⟩)
  have horder : (intoLaurent K (polynomialAtRoot ζ q)).orderTop = 0 :=
    le_antisymm (by simpa using HahnSeries.orderTop_le_of_coeff_ne_zero hq)
      (by simpa using (clears_iff_le_orderTop _ _).mp hregular)
  have hsplit := congrArg (polynomialAtRoot ζ) hfactor
  simp only [map_mul, map_pow, hX] at hsplit
  rw [← hsplit, map_mul, HahnSeries.orderTop_mul, horder, add_zero]
  change (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ P.rootMultiplicity ζ)).orderTop = _
  rw [HahnSeries.ofPowerSeries_X_pow, HahnSeries.orderTop_single one_ne_zero]

open scoped nonZeroDivisors in
theorem polynomialAtRoot_nonZeroDivisors (ζ : K) :
    (Polynomial K)⁰ ≤ (LaurentSeries K)⁰.comap ((intoLaurent K).comp (polynomialAtRoot ζ)) := by
  intro P hP
  change _ ∈ (LaurentSeries K)⁰
  rw [mem_nonZeroDivisors_iff_ne_zero] at hP ⊢
  change intoLaurent K (polynomialAtRoot ζ P) ≠ 0
  rw [← HahnSeries.orderTop_ne_top, orderTop_polynomialAtRoot ζ hP]
  exact WithTop.coe_ne_top

/-- Substitute `ζ + X` into a rational function, including its denominator. -/
def rationalAtRoot (ζ : K) : RatFunc K →+* LaurentSeries K :=
  RatFunc.liftRingHom ((intoLaurent K).comp (polynomialAtRoot ζ))
    (polynomialAtRoot_nonZeroDivisors ζ)

@[simp] theorem rationalAtRoot_X (ζ : K) :
    rationalAtRoot ζ RatFunc.X = intoLaurent K (base ζ) := by
  simp [rationalAtRoot, RatFunc.liftRingHom_X, polynomialAtRoot]

@[simp] theorem rationalAtRoot_C (ζ Y : K) :
    rationalAtRoot ζ (RatFunc.C Y) = intoLaurent K (PowerSeries.C Y) := by
  simp [rationalAtRoot, RatFunc.liftRingHom_C, polynomialAtRoot]

theorem orderTop_rationalAtRoot (ζ : K) {f : RatFunc K} (hf : f ≠ 0) :
    (rationalAtRoot ζ f).orderTop =
      (((f.num.rootMultiplicity ζ : ℤ) - f.denom.rootMultiplicity ζ : ℤ) : WithTop ℤ) := by
  let q := intoLaurent K (polynomialAtRoot ζ f.denom)
  have hd := RatFunc.denom_ne_zero f
  have hq : q ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, show q.orderTop = _ from orderTop_polynomialAtRoot ζ hd]
    exact WithTop.coe_ne_top
  have heq : rationalAtRoot ζ f * q = intoLaurent K (polynomialAtRoot ζ f.num) := by
    rw [rationalAtRoot, RatFunc.liftRingHom_apply]
    exact div_mul_cancel₀ _ hq
  have hord := congrArg HahnSeries.orderTop heq
  rw [HahnSeries.orderTop_mul, show q.orderTop = _ from orderTop_polynomialAtRoot ζ hd,
    orderTop_polynomialAtRoot ζ (RatFunc.num_ne_zero hf)] at hord
  exact (WithTop.add_right_inj (by exact WithTop.coe_ne_top)).mp
    (hord.trans (by rw [← WithTop.coe_add, sub_add_cancel]))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant over the rational function field before translating the base. -/
def rationalDeterminant (Y : K) (rows cols : ι → ℤ) : RatFunc K :=
  (Matrix.of fun i j => borderedEntry RatFunc.X (RatFunc.C Y) (rows i) (cols j)).det

theorem rationalAtRoot_determinant (ζ Y : K) (rows cols : ι → ℤ) :
    rationalAtRoot ζ (rationalDeterminant Y rows cols) = determinantAtRoot ζ Y rows cols := by
  unfold rationalDeterminant determinantAtRoot
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change rationalAtRoot ζ (borderedEntry RatFunc.X (RatFunc.C Y) (rows i) (cols j)) = _
  by_cases hi : rows i < 0 <;> by_cases hj : cols j < 0 <;>
    simp [borderedEntry, hi, hj, coreEntry, map_zpow₀, map_div₀]

variable [CharZero K]

/-- The signed local allowance compares multiplicities in the actual rational
determinant's reduced numerator and denominator. -/
theorem rootMultiplicity_rationalDeterminant {ζ : K} {e : ℕ} (he : 0 < e)
    (hζ : IsPrimitiveRoot ζ e) (Y : K) (rows cols : ι → ℤ) (mR mC : ℕ)
    (hrows : ∀ i, -(mR : ℤ) ≤ rows i) (hcols : ∀ j, -(mC : ℤ) ≤ cols j)
    (hdet : rationalDeterminant Y rows cols ≠ 0) :
    ((rationalDeterminant Y rows cols).denom.rootMultiplicity ζ : ℤ) -
      signedAllowance rows cols e ≤ (rationalDeterminant Y rows cols).num.rootMultiplicity ζ := by
  have h := (clears_iff_le_orderTop _ _).mp (clears_signedAllowance he hζ Y rows cols mR mC
    hrows hcols)
  rw [← rationalAtRoot_determinant, orderTop_rationalAtRoot ζ hdet, WithTop.coe_le_coe] at h
  omega

end

end LambertGap.RootLocal
