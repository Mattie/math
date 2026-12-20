module

public import Words
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

set_option autoImplicit false
namespace Erdos406Runs.Witness
open Finset

def pairs (S : Finset ℕ) := (S ×ˢ S).filter fun p => p.1 ≤ p.2
def trips (S : Finset ℕ) := (S ×ˢ (S ×ˢ S)).filter fun p =>
  p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2
def pairIndex (p : ℕ × ℕ) := p.1+p.2
def triIndex (p : ℕ × ℕ × ℕ) := p.1+p.2.1+p.2.2
def pairMult (p : ℕ × ℕ) : ℤ := if p.1 = p.2 then 1 else 2
def triMult (p : ℕ × ℕ × ℕ) : ℤ :=
  if p.1 = p.2.2 then 1 else if p.1 = p.2.1 ∨ p.2.1 = p.2.2 then 3 else 6
def crossMult (p : ℕ × ℕ × ℕ) : ℤ :=
  if p.1 = p.2.2 then 0 else if p.1 = p.2.1 ∨ p.2.1 = p.2.2 then 1 else 3
def marks (S : Finset ℕ) (Q : ℤ) := ∑ i ∈ S, Q^i
def off (S : Finset ℕ) (Q : ℤ) :=
  ∑ p ∈ pairs S, (if p.1 = p.2 then (0:ℤ) else 1) * Q^pairIndex p

end Erdos406Runs.Witness
