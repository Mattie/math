module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! The paths of a finite geometric truncation, represented by their endpoints and modes. -/

namespace LambertGap.Origin

open scoped BigOperators

/-- A matching of sources to targets and one mode for each source. -/
abbrev PathFamily (ι : Type*) (b : ℕ) := Equiv.Perm ι × (ι → Fin b)

variable {ι : Type*} {b : ℕ}

/-- Every path has positive length. -/
def Valid (src dst : ι → ℕ) (f : PathFamily ι b) : Prop :=
  ∀ i, src i < dst (f.1 i)

/-- A path crosses the cuts strictly above its source up to and including its target. -/
def Crosses (src dst : ι → ℕ) (f : PathFamily ι b) (i : ι) (k : ℕ) : Prop :=
  src i < k ∧ k ≤ dst (f.1 i)

/-- Two distinct paths visit the same cut in the same mode. -/
def Collision (src dst : ι → ℕ) (f : PathFamily ι b) : Prop :=
  ∃ k i j, i ≠ j ∧ Crosses src dst f i k ∧ Crosses src dst f j k ∧ f.2 i = f.2 j

variable [Fintype ι]

/-- The total exponent in the monomial of a path family. -/
def weight (src dst : ι → ℕ) (f : PathFamily ι b) : ℕ :=
  ∑ i, (f.2 i).val * (dst (f.1 i) - src i)

/-- The number of paths crossing a cut, as determined by the endpoint counts. -/
def cutDemand (src dst : ι → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i => src i < k).card -
    (Finset.univ.filter fun i => dst i < k).card

/-- A lower bound on the exponent of any family with no collisions. -/
def pathCost (src dst : ι → ℕ) (L : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 L, (cutDemand src dst k).choose 2

end LambertGap.Origin
