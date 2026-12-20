module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import GrowWord
public import RestartRows
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Finite words, denoted by their value as an integer. -/
set_option autoImplicit false
namespace Erdos406Runs.Witness
open Erdos406Runs.FirstZeroLow

def bit (w : ℤ) (i : ℕ) : ℤ := w / 3^i % 3
def block (Q w : ℤ) (p : ℕ) : ℤ := w / Q^p % Q

structure Word (n : ℕ) (w : ℤ) : Prop where
  nonneg : 0 ≤ w
  lt : w < 3^n
  clean : ∀ i < n, bit w i ≤ 1

def aa (j : ℕ) : ℤ := A j
def cc (j : ℕ) := Erdos406Runs.Restart.curve j

def actual (a e j : ℕ) : ℤ := (((4^(e*3^j)-1) / 3^(a+j) : ℕ) : ℤ)

def Layer (a e : ℕ) : Prop := 3^(a-1) ∣ e ∧ ¬ 3^a ∣ e

end Erdos406Runs.Witness
