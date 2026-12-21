module

public import CleanEntries
public import LevelHigh

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset

def tailStart (n : ℕ) := topDeg n + 1 - hiStart n
def padeLevel (n t : ℕ) := (t - tailStart n) / 578

def tailGain (n t j : ℕ) : ℝ :=
  if hiStart n ≤ j then 389*(padeLevel n t:ℝ)*((padeLevel n t:ℝ)-1) else 0

def negRow {n : ℕ} : DivergentIndex n → Row n :=
  Sum.elim (fun i => .inl (.inl i)) (fun t => .inr (.inl t))

def negExponent {n : ℕ} (z : Row n ↪ Col n) (i : DivergentIndex n) :=
  exponent (z (negRow i))

end FibFrame.Gates
