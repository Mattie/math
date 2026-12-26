import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Fintype.BigOperators

namespace BinaryRank

open Filter

/-- The initial shift n makes this a statement about all windows with n = O(M).
The sparse correction uses at most E signed binary digits. -/
def SparseLower (x : ℝ) : Prop :=
  ∀ C E : ℕ, ∀ᶠ M : ℕ in atTop, ∀ (q : ℕ) (p : ℤ) (n : ℕ)
    (a : Fin E → ℤ) (s : Fin E → ℕ),
    1 ≤ q → q ≤ 2^(C*M) → n ≤ C*M →
    (∀ i, |a i| ≤ 1) → (∀ i, s i ≤ C*M) →
    1 ≤ (2:ℝ)^M * q *
      |(q:ℝ) * 2^n * (x - ∑ i, (a i:ℝ) / 2^(s i)) - (p:ℝ)|

/-- A recurrence may leave unused positions on the right. -/
def Affine (v : ℕ → Fin 2) (N d : ℕ) : Prop :=
  ∃ m : ℕ, m ≤ d ∧ ∃ z : ℝ, ∃ A : Fin m → ℝ,
    ∀ j : ℕ, j+d < N → ((v (j+m)).val:ℝ) =
      z + ∑ i, A i * ((v (j+i.val)).val:ℝ)

def HalfOrder (x : ℝ) : Prop :=
  ∀ C E : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
  ∀ n d : ℕ, n ≤ C*N → ∀ v : ℕ → Fin 2, Affine v N d →
    ((Finset.range N).filter fun k => ⌊x * (2:ℝ)^(n+k+1)⌋₊ % 2 ≠ (v k).val).card ≤ E →
    (1/2 - ε) * (N:ℝ) ≤ d

end BinaryRank
