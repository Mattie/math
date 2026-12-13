module

public import LambertGap.Determinant
public import LambertGap.RootLocal
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-! The two regular polynomial evaluation families of the actual bordered Lambert matrix. -/

namespace LambertGap.RootLocal

open Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] {ζ : K}

/-- The node for a signed row index. -/
abbrev node (hz : ζ ≠ 0) (s : ℤ) : PowerSeries K :=
  ↑(baseUnit hz ^ s)

def rowShift (hz : ζ ≠ 0) (s : ℤ) (m : ℕ) : PowerSeries K :=
  ↑(baseUnit hz ^ (-(s * (m : ℤ))))

private theorem shift_mul_eval (hz : ζ ≠ 0) (s t : ℤ) (m : ℕ) (ht : -(m : ℤ) ≤ t) :
    intoLaurent K (rowShift hz s m *
      (Polynomial.X ^ ((m : ℤ) + t).toNat : (PowerSeries K)[X]).eval (node hz s)) =
      (intoLaurent K (base ζ)) ^ (s * t) := by
  have hp : intoLaurent K (base ζ) ≠ 0 := ((isUnit_base hz).map (intoLaurent K)).ne_zero
  have ht' : 0 ≤ (m : ℤ) + t := by omega
  simp only [rowShift, eval_pow, eval_X, map_mul, map_pow, intoLaurent_baseUnit_zpow]
  rw [← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg ht', ← zpow_add₀ hp]
  congr 1
  ring

variable [CharZero K]

def coreRowFactor (hz : ζ ≠ 0) (Y : K) (s : ℕ) : PowerSeries K :=
  PowerSeries.X * PowerSeries.C Y +
    ∑ k ∈ Finset.range s, scaledReciprocal hz (k + 1)

private theorem intoLaurent_coreRowFactor (hz : ζ ≠ 0) (Y : K) (s : ℕ) :
    intoLaurent K (coreRowFactor hz Y s) =
      uniformizer K * (intoLaurent K (PowerSeries.C Y) +
        ∑ k ∈ Finset.range s, 1 / (1 - (intoLaurent K (base ζ)) ^ (k + 1))) := by
  simp only [coreRowFactor, map_add, map_mul, map_sum, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [intoLaurent_scaledReciprocal hz (Nat.succ_pos k), mul_one_div]

/-- First family's column polynomial. The common shift makes every exponent nonnegative. -/
def firstColumn (K : Type*) [Field K] (m : ℕ) (t : ℤ) : (PowerSeries K)[X] :=
  if t < 0 then 0 else Polynomial.X ^ ((m : ℤ) + t).toNat

/-- Second family contains the triangular convolution and the negative columns. -/
def secondColumn (hz : ζ ≠ 0) (m : ℕ) (t : ℤ) : (PowerSeries K)[X] :=
  if t < 0 then Polynomial.X ^ ((m : ℤ) + t).toNat
  else ∑ j ∈ Finset.range t.toNat,
    Polynomial.C (scaledReciprocal hz (t.toNat - j)) *
      Polynomial.X ^ ((m : ℤ) + (j : ℤ)).toNat

def firstRow (hz : ζ ≠ 0) (Y : K) (m : ℕ) (s : ℤ) : PowerSeries K :=
  (if s < 0 then 1 else coreRowFactor hz Y s.toNat) * rowShift hz s m

def secondRow (hz : ζ ≠ 0) (m : ℕ) (s : ℤ) : PowerSeries K :=
  if s < 0 then 0 else rowShift hz s m

private theorem intoLaurent_firstFamily (hz : ζ ≠ 0) (Y : K) (m : ℕ) (s t : ℤ) :
    intoLaurent K (firstRow hz Y m s * (firstColumn K m t).eval (node hz s)) =
      firstPoleBlock (intoLaurent K (base ζ)) (intoLaurent K (PowerSeries.C Y))
        (uniformizer K) s t := by
  by_cases ht : t < 0
  · simp [firstColumn, firstPoleBlock, ht]
  have ht' : -(m : ℤ) ≤ t := by omega
  rw [firstColumn, firstRow, ite_eq_right ht, mul_assoc, map_mul, shift_mul_eval hz s t m ht']
  by_cases hs : s < 0
  · simp [hs, ht, firstPoleBlock]
  · simp only [firstPoleBlock, ht, hs, ite_false, intoLaurent_coreRowFactor]
    rw [← Int.toNat_of_nonneg (le_of_not_gt hs), ← Int.toNat_of_nonneg (le_of_not_gt ht)]
    simp only [← Int.natCast_mul, zpow_natCast, Int.toNat_natCast]

private theorem intoLaurent_secondFamily (hz : ζ ≠ 0) (m : ℕ) (s t : ℤ)
    (ht : -(m : ℤ) ≤ t) :
    intoLaurent K (secondRow hz m s * (secondColumn hz m t).eval (node hz s)) =
      secondPoleBlock (intoLaurent K (base ζ)) (uniformizer K) s t := by
  by_cases hs : s < 0
  · simp [secondRow, secondPoleBlock, hs]
  by_cases ht' : t < 0
  · simp only [secondRow, secondColumn, secondPoleBlock, hs, ht', ite_false, ite_true]
    exact shift_mul_eval hz s t m ht
  simp only [secondRow, secondColumn, secondPoleBlock, hs, ht', ite_false,
    Polynomial.eval_finsetSum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : 0 < t.toNat - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
  rw [eval_mul, eval_C, mul_left_comm, map_mul, intoLaurent_scaledReciprocal hz hj',
    shift_mul_eval hz s (j : ℤ) m (by omega)]
  rw [← Int.toNat_of_nonneg (le_of_not_gt hs)]
  simp only [← Int.natCast_mul, Int.toNat_natCast, zpow_natCast, mul_comm]

/-- The two polynomial families evaluate to the actual regularized entry. -/
theorem intoLaurent_twoFamilies (hz : ζ ≠ 0) (Y : K) (m : ℕ) (s t : ℤ)
    (ht : -(m : ℤ) ≤ t) :
    intoLaurent K (firstRow hz Y m s * (firstColumn K m t).eval (node hz s) +
      secondRow hz m s * (secondColumn hz m t).eval (node hz s)) =
      scaledCoreEntry (intoLaurent K (base ζ)) (intoLaurent K (PowerSeries.C Y))
        (uniformizer K) s t := by
  rw [map_add, intoLaurent_firstFamily, intoLaurent_secondFamily hz m s t ht,
    scaledCoreEntry_eq_add]

end

end LambertGap.RootLocal
