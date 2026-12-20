module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Sharp width bounds for paired ternary coefficients in a chain of powers of four

For J cubings we consider J+1 normalized powers of four at one cut
in the cubic term. The low residue x can depend on the coefficient.
The signed error S satisfies 3^(2J) |S| ≤ 3^p. Occurrence requires the
digits below the cut and the following n columns to use only 0 and 1.
-/

set_option autoImplicit false

namespace Erdos406Runs.FirstZeroLow

def A (j : Nat) := (3 ^ j - 1) / 2

end Erdos406Runs.FirstZeroLow

namespace Erdos406Runs.Restart
open Erdos406Runs.FirstZeroLow

/-- The coefficient A(j) · (A(j) − 1) / 4, given by its successive differences. -/
def curve : Nat → Int
  | 0 => 0
  | i+1 => curve i + 3^i*A i

def height (a : Nat) := a+(a-1)

/-- Signed remainder in the cubic term. The statements use J here equal to
twice the number of cubings. -/
def Cut (x J v l : Nat) (c : Int) : Prop :=
  ∃ S q : Int, 8*(x:Int)^3 = 3^v*c + S + 3^(v+l)*q ∧
    -(3:Int)^v ≤ 3^J*S ∧ 3^J*S ≤ 3^v

end Erdos406Runs.Restart

namespace Erdos406Runs.Witness
open Erdos406Runs.FirstZeroLow

def bit (w : ℤ) (i : ℕ) : ℤ := w / 3^i % 3

structure Word (n : ℕ) (w : ℤ) : Prop where
  nonneg : 0 ≤ w
  lt : w < 3^n
  clean : ∀ i < n, bit w i ≤ 1

def aa (j : ℕ) : ℤ := A j
def cc (j : ℕ) := Erdos406Runs.Restart.curve j
def actual (a e j : ℕ) : ℤ := (((4^(e*3^j)-1) / 3^(a+j) : ℕ) : ℤ)
def Layer (a e : ℕ) : Prop := 3^(a-1) ∣ e ∧ ¬ 3^a ∣ e

end Erdos406Runs.Witness

namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart

def CleanTo (n : ℕ) (z : ℤ) := Word n (z % 3^n)

def AtPower (a e : ℕ) (x : ℤ) :=
  0 < e ∧ Layer a e ∧ actual a e 0 % 3^a = x

def Occurs (J n : ℕ) (c : ℤ) :=
  ∃ (a p : ℕ) (x : ℤ) (e : ℕ), 1 ≤ a ∧ p+n ≤ a ∧ AtPower a e x ∧
    Cut x.toNat (2*J) p n c ∧ ∀ j ≤ J, CleanTo (height a+p+n) (actual a e j)

end Erdos406Runs.Intervals

namespace Erdos406Runs.Intervals.Paired

abbrev Bits := ℤ → Bool
def digit (b : Bool) : ℤ := if b then 1 else 0
def value (f : Bits) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m, 9^i * digit (f i)
def Padded (f : Bits) (m : ℕ) := ∀ i : ℤ, i < 0 ∨ m ≤ i → f i = false

/-- Low letter first, giving 8 times the base-nine value of the word. -/
def coefficient : List Bool → Int
  | [] => 0
  | b::w => 8 * (b.toNat : Int) + 9 * coefficient w

def paddedWord (w : List Bool) : List Bool :=
  [false,false,false] ++ w ++ [false,false,false]

/-- A test on the unread suffix. The bit operation consumes one letter. -/
abbrev Test := List Bool → Prop

def bit (b : Bool) (P : Test) : Test
  | [] => False
  | a :: w => a = b ∧ P w

def anyTail : Test := fun _ => True

/-- Zero or more copies of b b (!b) (!b), followed by b b b. -/
def repeatBlock (b : Bool) : Nat → Test
  | 0 => bit b (bit b (bit b anyTail))
  | n+1 => bit b (bit b (bit (!b) (bit (!b) (repeatBlock b n))))

def loopTail (b : Bool) : Test := fun w => ∃ n, repeatBlock b n w

def somewhere (P : Test) : Test
  | [] => False
  | a :: w => P (a :: w) ∨ somewhere P w

/-- Prefixes 0011100, 00111100 and 00011(0011)^h000 for all h ≥ 0, and their complements. -/
def forbidden7 (w : List Bool) : Prop :=
  bit false (bit false (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail)))))))) w ∨
      bit true (bit true (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail)))))))) w ∨
      bit false (bit false (bit false (bit true (bit true (loopTail false))))) w ∨
      bit true (bit true (bit true (bit false (bit false (loopTail true))))) w

/-- Prefixes 00011 and 00111, and their complements. -/
def forbidden8 (w : List Bool) : Prop :=
  bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (bit false (bit true (bit true (bit true (anyTail))))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit true (bit false (bit false (bit false (anyTail))))) w

/-- Every finite word, extended by zero, works for seven rows at every positive width. -/
theorem sevenRows {m n : Nat} {f : Bits} (hf : Padded f m) (hn : 0 < n) :
    Occurs 6 n (8 * value f m) := by sorry

/-- Eight rows. At width at least twice the length plus ten, the padded word
must avoid two fixed patterns, one family and their complements. -/
theorem eight (w : List Bool) {n : Nat} (hn : 2*w.length+10 ≤ n) :
    Occurs 7 n (coefficient w) ↔ ¬ somewhere forbidden7 (paddedWord w) := by sorry

/-- Nine rows. At width at least twice the length plus twelve, the padded word
must avoid four patterns of length five. -/
theorem nine (w : List Bool) {n : Nat} (hn : 2*w.length+12 ≤ n) :
    Occurs 8 n (coefficient w) ↔ ¬ somewhere forbidden8 (paddedWord w) := by sorry

/-- Removing one column from the eight-row threshold changes the answer
at every word length at least two. -/
theorem sharpEight (m : Nat) (hm : 2 ≤ m) :
    ∃ w : List Bool, w.length = m ∧ Occurs 7 (2*m+9) (coefficient w) ∧
      ¬ Occurs 7 (2*m+10) (coefficient w) := by sorry

/-- Removing one column from the nine-row threshold changes the answer
at every word length at least four. -/
theorem sharpNine (m : Nat) (hm : 4 ≤ m) :
    ∃ w : List Bool, w.length = m ∧ Occurs 8 (2*m+11) (coefficient w) ∧
      ¬ Occurs 8 (2*m+12) (coefficient w) := by sorry

/-- No family of bounded-length forbidden factors can replace the eight-row rule. -/
theorem unbounded (k : Nat) (F : List Bool → Prop) (bound : ∀ x, F x → x.length ≤ k) :
    ¬ ∀ w : List Bool, Occurs 7 (2*w.length+10) (coefficient w) ↔
      ∀ x, F x → ¬ List.IsInfix x (paddedWord w) := by sorry

end Erdos406Runs.Intervals.Paired
