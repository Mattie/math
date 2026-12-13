module

public import LambertGap.OriginBound
public import LambertGap.OriginShapeLabels
public import LambertGap.SignedEvaluation

@[expose] public section

/-! The finite origin bound for the two determinant families in the paper. -/
namespace LambertGap.Origin

open RootLocal

def fixedGapOriginCost (n : ℕ) : ℤ :=
  borderedOriginCost (fixedGapLabels n) (fixedGapLabels n) (1086 * n - 1)

def unequalOriginCost (n : ℕ) : ℤ :=
  max (borderedOriginCost (unequalRowLabels n) (unequalColLabels n) (174 * n - 1))
    (borderedOriginCost (unequalColLabels n) (unequalRowLabels n) (171 * n - 1))

variable {K : Type*} [Field K]

theorem orderTop_fixedGap_origin (n : ℕ) (Y : K) :
    (fixedGapOriginCost n : WithTop ℤ) ≤
      (rationalAtRoot 0 (rationalDeterminant Y
        (LambertGap.selectedIndex n) (LambertGap.selectedIndex n))).orderTop := by
  simpa only [fixedGapOriginCost, signedLabels_fixedGap] using
    orderTop_borderedRationalDeterminant Y (fixedGapEquiv n) (fixedGapEquiv n)
      (fixedGapLabels n) (fixedGapLabels n) (fixedGapLabels_mono n) (fixedGapLabels_mono n)
      (1086 * n - 1) (fixedGapLabels_le n)

/-- The larger of the forward and transposed finite bounds applies to the unequal determinant. -/
theorem orderTop_unequal_origin (n : ℕ) (Y : K) :
    (unequalOriginCost n : WithTop ℤ) ≤
      (rationalAtRoot 0 (rationalDeterminant Y (unequalRow n) (unequalCol n))).orderTop := by
  unfold unequalOriginCost
  rw [WithTop.coe_max, max_le_iff]
  constructor
  · simpa only [signedLabels_unequalRow, signedLabels_unequalCol] using
      orderTop_borderedRationalDeterminant (h := 160 * n) Y (unequalRowEquiv n)
        (unequalColEquiv n) (unequalRowLabels n) (unequalColLabels n)
        (unequalRowLabels_mono n) (unequalColLabels_mono n) (174 * n - 1) (unequalColLabels_le n)
  · rw [rationalDeterminant_swap]
    simpa only [signedLabels_unequalRow, signedLabels_unequalCol] using
      orderTop_borderedRationalDeterminant (h := 160 * n) Y (unequalColEquiv n)
        (unequalRowEquiv n) (unequalColLabels n) (unequalRowLabels n)
        (unequalColLabels_mono n) (unequalRowLabels_mono n) (171 * n - 1) (unequalRowLabels_le n)

/-- Any natural exponent below the finite origin cost gives the normalized integer polynomial. -/
theorem exists_eval_normalizedSignedClearedPolynomial_unequal_real_of_le_originCost
    (n N : ℕ) (d c : ℤ) (hd : d ≠ 0) (hN : (N : ℤ) ≤ unequalOriginCost n) :
    ∃ P : Polynomial ℤ, ∀ p : ℝ, 1 < p →
      p ^ N * P.eval₂ (Int.castRingHom ℝ) p =
        (d : ℝ) ^ (160 * n) *
        signedCyclotomicValue p (174 * n - 1)
          (signedAllowance (unequalRow n) (unequalCol n)) *
        (Matrix.of fun i j =>
          borderedEntry p ((c : ℝ) / (d : ℝ)) (unequalRow n i) (unequalCol n j)).det :=
  exists_eval_normalizedSignedClearedPolynomial_unequal_real n N d c hd
    ((WithTop.coe_le_coe.mpr hN).trans (orderTop_unequal_origin n ((c : ℝ) / (d : ℝ))))

end LambertGap.Origin
