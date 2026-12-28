module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Free ternary positions in powers of four

Specification for the nine targets in comparator.json. The declarations below
are questions for the comparator. The proofs live in the separate Solution
environment. Positions start at zero and rows run from zero through J.
-/

set_option autoImplicit false

namespace Erdos406Runs.Restart
section
attribute [local instance high] instPowNat
def height (a : Nat) := a+(a-1)
end
end Erdos406Runs.Restart

namespace Erdos406Runs.Witness

def bit (w : ℤ) (i : ℕ) : ℤ := w / 3^i % 3

structure Word (n : ℕ) (w : ℤ) : Prop where
  nonneg : 0 ≤ w
  lt : w < 3^n
  clean : ∀ i < n, bit w i ≤ 1

def actual (a e j : ℕ) : ℤ := (((4^(e*3^j)-1) / 3^(a+j) : ℕ) : ℤ)
def Layer (a e : ℕ) : Prop := 3^(a-1) ∣ e ∧ ¬ 3^a ∣ e

end Erdos406Runs.Witness

namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

def CleanTo (n : ℕ) (z : ℤ) := Word n (z % 3^n)

namespace Long.Gap

def lowBlock (a e : ℕ) : ℤ := actual a e 0 % 3^a

/-- At n = a we inspect the first 3a − 1 normalized digits in every row. -/
def HalfChain (a J n e : ℕ) : Prop :=
  Layer a e ∧ (∀ j ≤ J, CleanTo (height a+n) (actual a e j)) ∧
    lowBlock a e < (3:ℤ)^((a+1)/2)

namespace Sparse

def onesAt (a e : ℕ) := (range a).filter (fun i => bit (lowBlock a e) i = 1)

/-- Each subset must occur exactly, together with the compulsory units digit. -/
def Free (a J : ℕ) (S : Finset ℕ) :=
  0 ∉ S ∧ ∀ T ⊆ S, ∃ e, HalfChain a J a e ∧ onesAt a e = insert 0 T

def LocalTest (a J m : ℕ) (P : Finset ℕ) :=
  ∀ T ⊆ P, T.card ≤ m → ∃ e, HalfChain a J a e ∧ onesAt a e = insert 0 T

structure Rule (J : ℕ) (P : Finset ℕ) : Prop where
  distance : ∀ p ∈ P, ∀ q ∈ P, p < q → p+J < q
  distinct : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P,
    p < q → r < s → p+q = r+s → p = r ∧ q = s
  defect : ∀ p ∈ P, ∀ i ∈ P, ∀ q ∈ P, p < i → i < q → 2*i ≤ p+q ∨ p+q+J < 2*i

def progression (J : ℕ) : Finset ℕ := {7*(J+1),8*(J+1),9*(J+1),10*(J+1)}

variable {J a : ℕ} {P : Finset ℕ}

/-- Theorem 1. Arithmetic criterion in the upper range. -/
theorem high_iff (hP : P.Nonempty) (hj : 6 ≤ J) (ha : 6 ≤ a)
    (low : ∀ p ∈ P, a ≤ 3*p) :
    Free a J P ↔ Rule J P ∧ ∀ p ∈ P, 2*p+J+1 ≤ a := by sorry

/-- Realization with an arbitrary lower bound on the exponent. -/
theorem high_realize (hP : P.Nonempty) (low : ∀ p ∈ P, a ≤ 3*p)
    (hr : Rule J P) (high : ∀ p ∈ P, 2*p+J+1 ≤ a)
    {T : Finset ℕ} (ht : T ⊆ P) (limit : ℕ) :
    ∃ e > limit, HalfChain a J a e ∧ onesAt a e = insert 0 T := by sorry

/-- Theorem 1. Testing at most four positions suffices. -/
theorem four_test (hj : 6 ≤ J) (ha : 6 ≤ a) (low : ∀ p ∈ P, a ≤ 3*p) :
    Free a J P ↔ LocalTest a J 4 P := by sorry

/-- Theorem 1. Testing three positions can miss a repeated sum. -/
theorem four_sharp (hj : 6 ≤ J) :
    (progression J).card = 4 ∧ (∀ p ∈ progression J, 21*(J+1) ≤ 3*p) ∧
    LocalTest (21*(J+1)) J 3 (progression J) ∧ ¬ Free (21*(J+1)) J (progression J) := by sorry

/-- Theorem 2. The formal upper bound uses truncated natural subtraction. -/
theorem free_bounds (J a : ℕ) (hj : 6 ≤ J) (ha : 6 ≤ a) :
    (∀ k : ℕ, (24*k^2+3)*(J+1)+2 ≤ a → ∃ S : Finset ℕ, S.card=k ∧ Free a J S) ∧
    (∀ S : Finset ℕ, Free a J S → S.card^2 ≤ 2*(a-(5*J+4))+S.card) := by sorry

/-- Theorem 2. A common set of positions works for every cutoff. -/
theorem independent_positions (J k a : ℕ) (ha : (24*k^2+3)*(J+1)+2 ≤ a) :
    ∃ P : Finset ℕ, P.card=k ∧ 0 ∉ P ∧
      (∀ i ∈ P, (a+2)/3 ≤ i ∧ i ≤ (a+2)/3+(J+1)*(4*k^2)) ∧
      ∀ T ⊆ P, ∀ limit : ℕ, ∃ e > limit, HalfChain a J a e ∧ onesAt a e=insert 0 T := by sorry

end Sparse

namespace Three
open Sparse
variable {a : ℕ}

/-- Theorem 3. Layer five is exceptional for weight three. -/
theorem exact_three (ha : 1 ≤ a) (limit : ℕ) :
    (∃ e > limit, HalfChain a 6 a e ∧ (onesAt a e).card=3) ↔ a=5 ∨ 55 ≤ a := by sorry

/-- Theorem 3. The first free pair occurs at layer 55. -/
theorem two_free_spectrum (ha : 1 ≤ a) :
    (∃ P : Finset ℕ, P.card=2 ∧ Free a 6 P) ↔ 55 ≤ a := by sorry

/-- Theorem 3. One pair works for every cutoff. -/
theorem two_independent (ha : 55 ≤ a) :
    ∃ P : Finset ℕ, P.card=2 ∧ 0 ∉ P ∧
      ∀ T ⊆ P, ∀ limit : ℕ, ∃ e > limit, HalfChain a 6 a e ∧ onesAt a e=insert 0 T := by sorry

end Three
end Long.Gap
end Erdos406Runs.Intervals
