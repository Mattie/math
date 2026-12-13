module

public import LambertGap.RationalLocal

@[expose] public section

/-! Local orders for arbitrary polynomial representations of a rational function. -/

namespace LambertGap.RootLocal

noncomputable section

variable {K : Type*} [Field K]

@[simp] theorem rationalAtRoot_algebraMap (ζ : K) (P : Polynomial K) :
    rationalAtRoot ζ (algebraMap (Polynomial K) (RatFunc K) P) =
      intoLaurent K (polynomialAtRoot ζ P) := by
  exact RatFunc.liftRingHom_algebraMap _ _ _

/-- A polynomial representation need not be reduced to compute its local order. -/
theorem orderTop_rationalAtRoot_fraction (ζ : K) {f : RatFunc K}
    {P Q : Polynomial K} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hfrac : algebraMap (Polynomial K) (RatFunc K) Q * f =
      algebraMap (Polynomial K) (RatFunc K) P) :
    (rationalAtRoot ζ f).orderTop =
      (((P.rootMultiplicity ζ : ℤ) - Q.rootMultiplicity ζ : ℤ) : WithTop ℤ) := by
  have h := congrArg (fun x => (rationalAtRoot ζ x).orderTop) hfrac
  simp only [map_mul, rationalAtRoot_algebraMap, HahnSeries.orderTop_mul,
    orderTop_polynomialAtRoot ζ hP, orderTop_polynomialAtRoot ζ hQ] at h
  rw [add_comm] at h
  exact (WithTop.add_right_inj (by exact WithTop.coe_ne_top)).mp
    (h.trans (by rw [← WithTop.coe_add, sub_add_cancel]))

/-- Clearing a signed local allowance bounds multiplicities in any nonzero
polynomial representation. Zero numerators are handled separately by divisibility. -/
theorem rootMultiplicity_le_of_clears_fraction (ζ : K) {f : RatFunc K}
    {P Q : Polynomial K} {allowance : ℤ}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hfrac : algebraMap (Polynomial K) (RatFunc K) Q * f =
      algebraMap (Polynomial K) (RatFunc K) P)
    (hclear : Clears allowance (rationalAtRoot ζ f)) :
    (Q.rootMultiplicity ζ : ℤ) - allowance ≤ (P.rootMultiplicity ζ : ℤ) := by
  have h := (clears_iff_le_orderTop _ _).mp hclear
  rw [orderTop_rationalAtRoot_fraction ζ hP hQ hfrac, WithTop.coe_le_coe] at h
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [CharZero K]

/-- The signed determinant allowance applies to arbitrary numerator and
denominator polynomials, without a coprimality hypothesis. -/
theorem rootMultiplicity_fraction_rationalDeterminant {ζ : K} {e : ℕ} (he : 0 < e)
    (hζ : IsPrimitiveRoot ζ e) (Y : K) (rows cols : ι → ℤ) (mR mC : ℕ)
    (hrows : ∀ i, -(mR : ℤ) ≤ rows i) (hcols : ∀ j, -(mC : ℤ) ≤ cols j)
    {P Q : Polynomial K} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hfrac : algebraMap (Polynomial K) (RatFunc K) Q * rationalDeterminant Y rows cols =
      algebraMap (Polynomial K) (RatFunc K) P) :
    (Q.rootMultiplicity ζ : ℤ) - signedAllowance rows cols e ≤
      (P.rootMultiplicity ζ : ℤ) := by
  apply rootMultiplicity_le_of_clears_fraction ζ hP hQ hfrac
  rw [rationalAtRoot_determinant]
  exact clears_signedAllowance he hζ Y rows cols mR mC hrows hcols

end

end LambertGap.RootLocal
