module

public import Attain
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Integral representatives for split Hasse rows

Taking the least nonnegative representative of each residue weight gives one
family of natural numbers for all exponents. The corresponding row reduces
to the original Hasse row modulo the prime.
-/

namespace Expo.NaturalWitness

open Finset

/-- Weighted Hasse derivatives of `X ^ j` at natural-number frequencies. -/
def row (U : Finset ℕ) (d : ℕ → ℕ) (w : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ U, ∑ h ∈ range (d i), j.choose h * i ^ (j - h) * w h i

/-- The same integral rows can be read in any commutative ring. -/
theorem cast_row (R : Type*) [CommRing R] (U : Finset ℕ) (d : ℕ → ℕ)
    (w : ℕ → ℕ → ℕ) (j : ℕ) :
    ((row U d w j : ℕ) : R) =
      Moments.hasseRow U d (fun i ↦ (i : R)) (fun h i ↦ (w h i : R)) j := by
  simp only [row, Moments.hasseRow, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, smul_eq_mul]

/-- Divisibility of a lifted row is equivalent to vanishing of its residue. -/
theorem dvd_row_val_iff {p : ℕ} [NeZero p] (U : Finset ℕ) (d : ℕ → ℕ)
    (v : ℕ → ℕ → ZMod p) (j : ℕ) :
    p ∣ row U d (fun h i ↦ (v h i).val) j ↔
      Moments.hasseRow U d (fun i ↦ (i : ZMod p)) v j = 0 := by
  rw [← ZMod.natCast_eq_zero_iff, cast_row]
  simp only [ZMod.natCast_zmod_val]

/-- At the optimal two-digit exponent the row is a unit modulo `p`. Rows of
smaller digit sum and smaller exponents of equal digit sum are divisible by `p`. -/
theorem witness {p n b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hn : n ≤ p)
    (hlo : Triangle.T (b + 1) ≤ n) (hhi : n < Triangle.T (b + 2)) :
    ∃ (U : Finset ℕ) (d : ℕ → ℕ) (w : ℕ → ℕ → ℕ), (∑ i ∈ U, d i) ≤ n ∧
      ¬(p ∣ row U d w (b * p + Triangle.bonus n b)) ∧
      ∀ j, (Nat.digits p j).sum < (Nat.digits p (b * p + Triangle.bonus n b)).sum ∨
        (Nat.digits p j).sum = (Nat.digits p (b * p + Triangle.bonus n b)).sum ∧
          j < b * p + Triangle.bonus n b → p ∣ row U d w j := by
  let : Fact p.Prime := ⟨hp⟩
  have hd := Triangle.digit_sum_le hb hlo hhi
  have hs : Triangle.bonus n b + b < p := by omega
  obtain ⟨hc, v, ha, hz⟩ := Attain.hasse_digit_witness (ZMod p) hp hs rfl
  let U := range (Triangle.bonus n b + b + 1)
  let d := Triangle.multiplicity (Triangle.bonus n b) b
  refine ⟨U, d, fun h i ↦ (v h i).val, hc.le.trans (Triangle.attainable hlo hhi), ?_, ?_⟩
  · exact fun h ↦ ha ((dvd_row_val_iff U d v _).mp h)
  · exact fun j hj ↦ (dvd_row_val_iff U d v j).mpr (hz j hj)

end Expo.NaturalWitness
