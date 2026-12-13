module

public import LambertGap.LocalHighIndex

@[expose] public section

/-! The two index choices of the Lambert preprint. -/

namespace LambertGap.RootLocal

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

private theorem selectedIndex_lower_bound (n : ℕ) (i : Fin (matrixSize n)) :
    -(borderWidth n : ℤ) ≤ selectedIndex n i := by
  unfold selectedIndex
  split
  · omega
  · dsimp only
    omega

theorem coreHeight_fixedGap (n : ℕ) :
    coreHeight (selectedIndex n) (selectedIndex n) = height n := by
  unfold coreHeight
  simp only [Fintype.card_fin, selectedIndex_neg_iff, Fin.card_filter_val_lt]
  rw [min_eq_right (by unfold matrixSize; omega)]
  unfold matrixSize
  omega

theorem clears_fixedGap {ζ : K} {e : ℕ} (he : 0 < e) (hζ : IsPrimitiveRoot ζ e)
    (Y : K) (n : ℕ) :
    Clears (signedClearerExponent n e)
      (gapDeterminant n (intoLaurent K (base ζ)) (intoLaurent K (PowerSeries.C Y))) := by
  have h := clears_signedAllowance he hζ Y (selectedIndex n) (selectedIndex n)
    (borderWidth n) (borderWidth n) (selectedIndex_lower_bound n) (selectedIndex_lower_bound n)
  have hdet : determinantAtRoot ζ Y (selectedIndex n) (selectedIndex n) =
      gapDeterminant n (intoLaurent K (base ζ)) (intoLaurent K (PowerSeries.C Y)) := rfl
  rw [hdet] at h
  simpa only [signedAllowance, highIndexCount, coreHeight_fixedGap, collisionCount,
    min_self, Nat.cast_add, two_mul, signedClearerExponent, residueClassSize] using h

/-- The common matrix dimension for the unequal borders at height `160n`. -/
def unequalSize (n : ℕ) : ℕ := 177 * n

def shiftedIndex (width shift i : ℕ) : ℤ :=
  (i : ℤ) - (width : ℤ) + if i < width then 0 else (shift : ℤ)

private theorem shiftedIndex_neg_iff (width shift i : ℕ) :
    shiftedIndex width shift i < 0 ↔ i < width := by
  unfold shiftedIndex
  split <;> omega

private theorem shiftedIndex_lower_bound (width shift i : ℕ) :
    -(width : ℤ) ≤ shiftedIndex width shift i := by
  unfold shiftedIndex
  split <;> omega

private theorem shiftedIndex_strictMono (width shift : ℕ) :
    StrictMono (shiftedIndex width shift) := by
  intro i j hij
  unfold shiftedIndex
  split <;> split <;> omega

private theorem range_shiftedIndex (size width shift : ℕ) (hwidth : width ≤ size) :
    Set.range (fun i : Fin size => shiftedIndex width shift i.val) =
      Set.Ico (-(width : ℤ)) 0 ∪ Set.Ico (shift : ℤ) ((size : ℤ) - width + shift) := by
  ext z
  simp only [Set.mem_range, Set.mem_union, Set.mem_Ico]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    unfold shiftedIndex
    split <;> omega
  · rintro (h | h)
    · have hi : 0 ≤ z + (width : ℤ) := by omega
      have hj : (z + (width : ℤ)).toNat < width := by omega
      refine ⟨⟨_, hj.trans_le hwidth⟩, ?_⟩
      rw [shiftedIndex, ite_eq_left hj, Int.toNat_of_nonneg hi]
      omega
    · have hi : 0 ≤ z - (shift : ℤ) + width := by omega
      have hj : (z - (shift : ℤ) + width).toNat < size := by omega
      have hk : ¬ (z - (shift : ℤ) + width).toNat < width := by omega
      refine ⟨⟨_, hj⟩, ?_⟩
      rw [shiftedIndex, ite_eq_right hk, Int.toNat_of_nonneg hi]
      omega

/-- Row labels `[-9n,0) ∪ [3n,171n)`, in increasing order. -/
def unequalRow (n : ℕ) (i : Fin (unequalSize n)) : ℤ :=
  shiftedIndex (9 * n) (3 * n) i.val

/-- Column labels `[-8n,0) ∪ [5n,174n)`, in increasing order. -/
def unequalCol (n : ℕ) (i : Fin (unequalSize n)) : ℤ :=
  shiftedIndex (8 * n) (5 * n) i.val

theorem unequalRow_strictMono (n : ℕ) : StrictMono (unequalRow n) :=
  fun _ _ h => shiftedIndex_strictMono _ _ h

theorem unequalCol_strictMono (n : ℕ) : StrictMono (unequalCol n) :=
  fun _ _ h => shiftedIndex_strictMono _ _ h

theorem range_unequalRow (n : ℕ) :
    Set.range (unequalRow n) =
      Set.Ico (-(9 * (n : ℤ))) 0 ∪ Set.Ico (3 * (n : ℤ)) (171 * (n : ℤ)) := by
  unfold unequalRow
  rw [range_shiftedIndex _ _ _ (by unfold unequalSize; omega)]
  simp only [unequalSize, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  congr 1
  ring

theorem range_unequalCol (n : ℕ) :
    Set.range (unequalCol n) =
      Set.Ico (-(8 * (n : ℤ))) 0 ∪ Set.Ico (5 * (n : ℤ)) (174 * (n : ℤ)) := by
  unfold unequalCol
  rw [range_shiftedIndex _ _ _ (by unfold unequalSize; omega)]
  simp only [unequalSize, Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  congr 1
  ring

theorem coreHeight_unequal (n : ℕ) :
    coreHeight (unequalRow n) (unequalCol n) = 160 * n := by
  unfold coreHeight
  simp only [unequalRow, unequalCol, shiftedIndex_neg_iff, Fintype.card_fin,
    Fin.card_filter_val_lt]
  unfold unequalSize
  rw [min_eq_right (by omega : 9 * n ≤ 177 * n), min_eq_right (by omega : 8 * n ≤ 177 * n)]
  omega

/-- The sharper signed pole allowance for the shape used for `46/9`. -/
theorem clears_unequal {ζ : K} {e : ℕ} (he : 0 < e) (hζ : IsPrimitiveRoot ζ e)
    (Y : K) (n : ℕ) :
    Clears (min (highIndexCount (unequalRow n) (unequalCol n) e : ℤ)
      (min ((160 * n : ℕ) - (collisionCount (unequalRow n) e : ℤ))
        ((160 * n : ℕ) - (collisionCount (unequalCol n) e : ℤ))))
      (determinantAtRoot ζ Y (unequalRow n) (unequalCol n)) := by
  simpa only [signedAllowance, coreHeight_unequal] using
    clears_signedAllowance he hζ Y (unequalRow n) (unequalCol n) (9 * n) (8 * n)
      (fun i => shiftedIndex_lower_bound _ _ i.val)
      (fun j => shiftedIndex_lower_bound _ _ j.val)

theorem orderTop_fixedGap {ζ : K} {e : ℕ} (he : 0 < e) (hζ : IsPrimitiveRoot ζ e)
    (Y : K) (n : ℕ) :
    ((-signedClearerExponent n e : ℤ) : WithTop ℤ) ≤
      (gapDeterminant n (intoLaurent K (base ζ)) (intoLaurent K (PowerSeries.C Y))).orderTop :=
  (clears_iff_le_orderTop _ _).mp (clears_fixedGap he hζ Y n)

theorem orderTop_unequal {ζ : K} {e : ℕ} (he : 0 < e) (hζ : IsPrimitiveRoot ζ e)
    (Y : K) (n : ℕ) :
    ((-signedAllowance (unequalRow n) (unequalCol n) e : ℤ) : WithTop ℤ) ≤
      (determinantAtRoot ζ Y (unequalRow n) (unequalCol n)).orderTop :=
  (clears_iff_le_orderTop _ _).mp (by
    simpa only [signedAllowance, coreHeight_unequal] using clears_unequal he hζ Y n)

end

end LambertGap.RootLocal
