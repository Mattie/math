module

public import LambertGap.RationalLocal

@[expose] public section

/-! The geometric borders and nonnegative core in separate index partitions. -/
namespace LambertGap.Origin

open RootLocal

noncomputable section

variable {ι κ K : Type*} [Field K] {m mR nR mC nC n : ℕ}

/-- Assign the negative labels to the left summand and the given nonnegative
labels to the right summand, then transport to the matrix index type. -/
def signedLabels (e : Fin m ⊕ Fin n ≃ ι) (s : Fin n → ℕ) (i : ι) : ℤ :=
  (e.symm i).elim (fun j => -((j.val + 1 : ℕ) : ℤ)) (fun j => (s j : ℤ))

@[simp]
theorem signedLabels_inl (e : Fin m ⊕ Fin n ≃ ι) (s : Fin n → ℕ) (j : Fin m) :
    signedLabels e s (e (.inl j)) = -((j.val + 1 : ℕ) : ℤ) := by
  simp [signedLabels]

@[simp]
theorem signedLabels_inr (e : Fin m ⊕ Fin n ≃ ι) (s : Fin n → ℕ) (j : Fin n) :
    signedLabels e s (e (.inr j)) = (s j : ℤ) := by
  simp [signedLabels]

/-- The bordered matrix with each rational entry expanded at the origin. -/
def originBorderMatrix (Y : K) (rows : ι → ℤ) (cols : κ → ℤ) : Matrix ι κ (LaurentSeries K) :=
  Matrix.of fun i j => rationalAtRoot 0 (borderedEntry RatFunc.X (RatFunc.C Y) (rows i) (cols j))

variable (Y : K) (eR : Fin mR ⊕ Fin nR ≃ ι) (eC : Fin mC ⊕ Fin nC ≃ κ)
variable (s : Fin nR → ℕ) (t : Fin nC → ℕ)

private theorem negative_border_label {m : ℕ} (j : Fin m) : -((j.val + 1 : ℕ) : ℤ) < 0 := by
  omega

@[simp]
theorem originBorderMatrix_inl_inl (i : Fin mR) (j : Fin mC) :
    originBorderMatrix Y (signedLabels eR s) (signedLabels eC t) (eR (.inl i)) (eC (.inl j)) = 0 := by
  simp only [originBorderMatrix, Matrix.of_apply, signedLabels_inl, borderedEntry,
    ite_eq_left (negative_border_label i), ite_eq_left (negative_border_label j), map_zero]

@[simp]
theorem originBorderMatrix_inl_inr (i : Fin mR) (j : Fin nC) :
    originBorderMatrix Y (signedLabels eR s) (signedLabels eC t) (eR (.inl i)) (eC (.inr j)) =
      rationalAtRoot (0 : K) (RatFunc.X ^ (-((i.val + 1 : ℕ) : ℤ) * (t j : ℤ))) := by
  simp only [originBorderMatrix, Matrix.of_apply, signedLabels_inl, signedLabels_inr, borderedEntry,
    ite_eq_left (negative_border_label i), ite_eq_right (not_lt_of_ge (Int.natCast_nonneg (t j)))]

@[simp]
theorem originBorderMatrix_inr_inl (i : Fin nR) (j : Fin mC) :
    originBorderMatrix Y (signedLabels eR s) (signedLabels eC t) (eR (.inr i)) (eC (.inl j)) =
      rationalAtRoot (0 : K) (RatFunc.X ^ (-((j.val + 1 : ℕ) : ℤ) * (s i : ℤ))) := by
  simp only [originBorderMatrix, Matrix.of_apply, signedLabels_inr, signedLabels_inl, borderedEntry,
    ite_eq_right (not_lt_of_ge (Int.natCast_nonneg (s i))), ite_eq_left (negative_border_label j),
    mul_comm (s i : ℤ)]

@[simp]
theorem originBorderMatrix_inr_inr (i : Fin nR) (j : Fin nC) :
    originBorderMatrix Y (signedLabels eR s) (signedLabels eC t) (eR (.inr i)) (eC (.inr j)) =
      rationalAtRoot (0 : K) (coreEntry RatFunc.X (RatFunc.C Y) (s i) (t j)) := by
  simp only [originBorderMatrix, Matrix.of_apply, signedLabels_inr, borderedEntry,
    ite_eq_right (not_lt_of_ge (Int.natCast_nonneg (s i))), ite_eq_right (not_lt_of_ge (Int.natCast_nonneg (t j))),
    Int.toNat_natCast]

end

end LambertGap.Origin
