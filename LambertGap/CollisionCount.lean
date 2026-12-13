module

public import Mathlib.Data.Nat.Choose.Basic
public import LambertGap.Determinant

@[expose] public section

namespace LambertGap

/-- Pair collisions that remain when one residue class of size `n` is split as
evenly as possible between two blocks. -/
def balancedPairs (n : ℕ) : ℕ := (n / 2).choose 2 + ((n + 1) / 2).choose 2

private theorem balancedPairs_le_of_le {j k : ℕ} (hjk : j ≤ k) :
    balancedPairs (j + k) ≤ j.choose 2 + k.choose 2 := by
  by_cases h : k ≤ j + 1
  · have hfloor : (j + k) / 2 = j := by omega
    have hceil : (j + k + 1) / 2 = k := by omega
    simp [balancedPairs, hfloor, hceil]
  · have hnext : j + 1 ≤ k - 1 := by omega
    have ih := balancedPairs_le_of_le hnext
    have hsum : (j + 1) + (k - 1) = j + k := by omega
    rw [hsum] at ih
    have hleft : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    have hright : k.choose 2 = (k - 1).choose 2 + (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    omega
termination_by k - j

/-- The collision bound holds for every split, including a split constrained to put
particular rows in a given block. -/
theorem balancedPairs_le (j k : ℕ) : balancedPairs (j + k) ≤ j.choose 2 + k.choose 2 := by
  rcases le_total j k with h | h
  · exact balancedPairs_le_of_le h
  · simpa only [Nat.add_comm] using balancedPairs_le_of_le h

/-- Count the chosen rows in one residue class, including the negative border. -/
def residueClassSize (n e r : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => selectedIndex n i % (e : ℤ) = (r : ℤ))).card

/-- The two finite estimates in the manuscript give a signed cyclotomic exponent. -/
def signedClearerExponent (n e : ℕ) : ℤ :=
  let highRows := (Finset.univ.filter (fun i => (e : ℤ) ≤ selectedIndex n i)).card
  let collisionCount := ∑ r ∈ Finset.range e, balancedPairs (residueClassSize n e r)
  min (2 * (highRows : ℤ)) ((height n : ℤ) - (collisionCount : ℤ))

end LambertGap
