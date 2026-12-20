module

public import Mathlib.Data.Int.ModEq
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Exact counts of ternary digit arrays in a chain of powers of four

Row j is the ternary expansion of (4^(e·3^j) − 1)/3^(a+j), where a = 1 + v₃(e).
A clean word uses only digits zero and one. We observe n digits of each row
starting at h = 2a − 1 + p, and require every earlier digit to be clean.
The cut imposes p + n ≤ a and 8x³ = S + 3^p c modulo 3^(p+n), with
3^(2J) |S| ≤ 3^p, where x is row zero reduced modulo 3^a.
-/

set_option autoImplicit false

-- The low digit and carry definitions use the power instance from Init.
section
attribute [local instance high] instPowNat
namespace Erdos406Runs.FirstZeroLow

def A (j : Nat) := (3 ^ j - 1) / 2

end Erdos406Runs.FirstZeroLow

namespace Erdos406Runs.Restart
open Erdos406Runs.FirstZeroLow

-- Triangular selection used in the reduction to two parameters.
-- The following recursion and curve share the same natural number matcher.
abbrev Rows := Nat → Nat

def selectRows (U : Rows) (p : Nat) : Rows
  | 0 => U 0/3^p
  | i+1 => selectRows U p i % 3^i + 3^i*(U (i+1)/3^(p+i))

/-- The coefficient A(j) · (A(j) − 1) / 4, given by its successive differences. -/
def curve : Nat → Int
  | 0 => 0
  | i+1 => curve i + 3^i*A i

def height (a : Nat) := a+(a-1)

/-- Signed remainder in the cubic term. The statements use J here equal to
twice the number of cubings. -/
def Cut (x J v l : Nat) (c : Int) : Prop :=
  ∃ S q : Int, 8*(x:Int)^(3:Nat) = 3^v*c + S + 3^(v+l)*q ∧
    -(3:Int)^v ≤ 3^J*S ∧ 3^J*S ≤ 3^v

end Erdos406Runs.Restart
end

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

def Visible (h n : ℕ) (z w : ℤ) :=
  CleanTo h z ∧ z / 3^h ≡ w [ZMOD (3:ℤ)^n]

def AtPower (a e : ℕ) (x : ℤ) :=
  0 < e ∧ Layer a e ∧ actual a e 0 % 3^a = x

def Pattern (w y c : ℤ) (j : ℕ) := w + aa j * y + cc j * c

/-- Each choice of the two free inputs occurs at arbitrarily large exponents.
For a clean first word we can require any finite clean depth in row zero. -/
def Realizes (a p J n : ℕ) (x c : ℤ) :=
  ∀ (w y : ℤ) (limit depth : ℕ), ∃ e > limit, AtPower a e x ∧
    (CleanTo n w → CleanTo depth (actual a e 0)) ∧
    ∀ j ≤ J, Visible (height a+p) n (actual a e j) (Pattern w y c j)

def First (a : ℕ) (x : ℤ) :=
  20 ≤ a ∧ Word a x ∧ x % 3 = 1 ∧ ∃ t : ℕ, a = 3*t+2 ∧ 3^t ≤ x ∧ x < 3^(t+1)

def Interior (a p J n : ℕ) (x c : ℤ) :=
  First a x ∧ p+n ≤ a ∧ Cut x.toNat (2*J) p n c

def Works (J n : ℕ) (c : ℤ) :=
  ∃ w y : ℤ, ∀ j ≤ J, CleanTo n (Pattern w y c j)

def Occurs (J n : ℕ) (c : ℤ) :=
  ∃ (a p : ℕ) (x : ℤ) (e : ℕ), 1 ≤ a ∧ p+n ≤ a ∧ AtPower a e x ∧
    Cut x.toNat (2*J) p n c ∧ ∀ j ≤ J, CleanTo (height a+p+n) (actual a e j)

-- Compile the slope recursion with its own matcher, as in NoWrap.
set_option bootstrap.genMatcherCode false in
/-- The coefficient 3(9^j − 1)/8. -/
def slope : ℕ → ℤ
  | 0 => 0
  | j+1 => slope j + 3^(2*j+1)

def Shape (J n : ℕ) (c : ℤ) (W : ℕ → ℤ) :=
  ∃ d : ℤ, ∃ b : ℕ → ℤ, ∀ j < J, (0 ≤ b j ∧ b j ≤ 1) ∧
    W (j+1) - 3*W j ≡ d + b j + slope j*c [ZMOD (3:ℤ)^n]

def HasArray (J n : ℕ) (c : ℤ) (W : ℕ → ℤ) :=
  ∃ (a p : ℕ) (x : ℤ) (e : ℕ), 1 ≤ a ∧ p+n ≤ a ∧ AtPower a e x ∧
    Cut x.toNat (2*J) p n c ∧ ∀ j ≤ J, Visible (height a+p) n (actual a e j) (W j)

abbrev Digit (n : ℕ) := Fin (3^n)
abbrev ArrayWords (J n : ℕ) := Fin (J+1) → Digit n

def row {J n : ℕ} (W : ArrayWords J n) (j : ℕ) : ℤ :=
  if h : j < J+1 then (W ⟨j,h⟩ : ℕ) else 0

abbrev Fixed (J n : ℕ) (c : ℤ) := {w : ArrayWords J n // HasArray J n c (row w)}
abbrev All (J n : ℕ) := {w : ArrayWords J n // ∃ c, HasArray J n c (row w)}
def span (J n : ℕ) := n+2*J+6

variable {J n : ℕ} {c c' : ℤ} {W V : ℕ → ℤ}

/-- Theorem 1. For at least three cubings and any positive width, exactly
the arrays whose adjusted differences lie in one cyclic adjacent pair occur. -/
theorem rectangles (hj : 3 ≤ J) (hn : 0 < n) :
    HasArray J n c W ↔ Shape J n c W := by sorry

/-- Theorem 1. One valuation and cut work for every coefficient. For each
coefficient one low residue realizes all allowed arrays at unbounded exponents.
This direction also holds for fewer than three cubings. -/
theorem allArrays (hn : 0 < n) (J : ℕ) :
    ∃ a p : ℕ, a ≤ 9900*(n+3*J+6)*(208*n)^4+2 ∧
    ∀ c : ℤ, ∃ x : ℤ, Interior a p J n x c ∧
      ∀ W, Shape J n c W → ∀ N : ℕ, ∃ e > N, AtPower a e x ∧
        ∀ j ≤ J, Visible (height a+p) n (actual a e j) (W j) := by sorry

/-- Theorem 1. Agreement of the first three words in the recurrence recovers
the coefficient modulo 3^(n−1). -/
theorem readThree (hj : 2 ≤ J) (hn : 0 < n) (h : Shape J n c W)
    (k : Shape J n c' V) (eq : ∀ j ≤ 2, W j ≡ V j [ZMOD (3:ℤ)^n]) :
    c ≡ c' [ZMOD (3:ℤ)^(n-1)] := by sorry

/-- Theorem 1. An occurring array is shared by precisely the coefficients
that agree modulo 3^(n−1). -/
theorem distinguish (hj : 3 ≤ J) (hn : 0 < n) (h : HasArray J n c W) :
    HasArray J n c' W ↔ c ≡ c' [ZMOD (3:ℤ)^(n-1)] := by sorry

/-- Theorem 1. Count distinct arrays at a specified coefficient. -/
theorem fixedCount (hj : 3 ≤ J) (hn : 0 < n) (c : ℤ) :
    Nat.card (Fixed J n c) = 3^(2*n) * (2^J-1) := by sorry

/-- Theorem 1. Count the union of arrays over every coefficient. -/
theorem allCount (hj : 3 ≤ J) (hn : 0 < n) :
    Nat.card (All J n) = 3^(3*n-1) * (2^J-1) := by sorry

/-- Theorem 2. When the width is at least the number of cubings, there is
a clean array if and only if the two free inputs can give clean pattern words. -/
theorem criterion (hj : 3 ≤ J) (hn : J ≤ n) :
    Occurs J n c ↔ Works J n c := by sorry

/-- Lemma 4. Realize all two-input patterns at a common cut, allowing l
extra digits before the coefficient and every positive width n. -/
theorem construct (hn : 0 < n) (J l : ℕ) :
    ∃ a p : ℕ, a ≤ 9900*span J (l+n)*(208*n)^4+2 ∧
    ∀ c : ℤ, ∃ x : ℤ, Interior a p J (l+n) x (3^l*c) ∧
      Realizes a p J (l+n) x (3^l*c) := by sorry

end Erdos406Runs.Intervals
