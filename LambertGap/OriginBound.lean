module

public import LambertGap.OriginBorderShape
public import LambertGap.OriginDoubleBorder
public import LambertGap.OriginSelectedCoreBound
public import LambertGap.CoreSymmetry

@[expose] public section

/-! Finite order at zero for the bordered rational Lambert determinant. -/
namespace LambertGap.Origin

open RootLocal
open scoped Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The least-label finite core cost, less the two worst possible border costs. -/
def borderedOriginCost {h mR mC : ℕ} (s : Fin (h + mC) → ℕ) (t : Fin (h + mR) → ℕ)
    (L : ℕ) : ℤ :=
  (coreOriginCost (s ∘ Fin.castLEEmb (Nat.le_add_right h mC))
    (t ∘ Fin.castLEEmb (Nat.le_add_right h mR)) L : ℤ) -
    (borderPairingCost s (Nat.le_add_left mC h) : ℤ) -
    (borderPairingCost t (Nat.le_add_left mR h) : ℤ)

/-- The origin estimate for the full rational determinant, uniformly in the free parameter. -/
theorem orderTop_borderedRationalDeterminant {h mR mC : ℕ}
    (Y : K) (eR : Fin mR ⊕ Fin (h + mC) ≃ ι) (eC : Fin mC ⊕ Fin (h + mR) ≃ ι)
    (s : Fin (h + mC) → ℕ) (t : Fin (h + mR) → ℕ)
    (hs : Monotone s) (ht : Monotone t) (L : ℕ) (hL : ∀ j, t j ≤ L) :
    (borderedOriginCost s t L : WithTop ℤ) ≤ (rationalAtRoot 0
      (rationalDeterminant Y (signedLabels eR s) (signedLabels eC t))).orderTop := by
  unfold rationalDeterminant
  rw [RingHom.map_det]
  change _ ≤ (originBorderMatrix Y (signedLabels eR s) (signedLabels eC t)).det.orderTop
  exact orderTop_det_ge_of_doubleBorder eR eC s t hs ht _ _
    (originBorderMatrix_inl_inl Y eR eC s t)
    (originBorderMatrix_inl_inr Y eR eC s t)
    (originBorderMatrix_inr_inl Y eR eC s t) (by
      intro R C
      have he : (originBorderMatrix Y (signedLabels eR s) (signedLabels eC t)).submatrix
          (fun i => eR (.inr (R i))) (fun j => eC (.inr (C j))) =
          (rationalAtRoot 0).mapMatrix
            (Matrix.of fun i j => coreEntry RatFunc.X (RatFunc.C Y) (s (R i)) (t (C j))) := by
        apply Matrix.ext
        intro i j
        exact originBorderMatrix_inr_inr Y eR eC s t (R i) (C j)
      rw [he, ← RingHom.map_det]
      exact orderTop_selectedCoreDeterminant Y s t hs ht R C (Nat.le_add_right h mC)
        (Nat.le_add_right h mR) L hL)

/-- Either orientation gives the same rational determinant. -/
theorem rationalDeterminant_swap (Y : K) (rows cols : ι → ℤ) :
    rationalDeterminant Y rows cols = rationalDeterminant Y cols rows := by
  have hg (k : ℕ) (hk : 0 < k) : 1 - (RatFunc.X : RatFunc K) ^ k ≠ 0 := by
    intro h
    have hpow := orderTop_rationalAtRoot_X_zpow (K := K) (k : ℤ)
    rw [zpow_natCast, ← sub_eq_zero.mp h, map_one, HahnSeries.orderTop_one] at hpow
    have : (0 : ℤ) = (k : ℤ) := WithTop.coe_eq_coe.mp hpow
    omega
  unfold rationalDeterminant
  rw [← Matrix.det_transpose (Matrix.of (fun (i j : ι) =>
    borderedEntry RatFunc.X (RatFunc.C Y) (cols i) (rows j)))]
  congr 1
  ext i j
  exact borderedEntry_symm RatFunc.X (RatFunc.C Y) RatFunc.X_ne_zero hg (rows i) (cols j)

end LambertGap.Origin
