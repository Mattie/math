module

public import StarDualGate
public import ExpansionDefs
public import LevelOverlapDefs

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

structure Assignment (n : ℕ) where
  d : RootIndex n → ℕ
  Q : Grid n → Bool
  a : Grid n → ℕ

structure Valid (s : Assignment n) : Prop where
  pos_le : ∀ i ∈ band n true, s.d i ≤ jetLength n
  pos_disjoint : ∀ i ∈ band n true, ∀ k ∈ band n true,
    gateKind i = gateKind k → s.d i < jetLength n → s.d i = s.d k → i=k
  sample_le : ∀ i, s.a i ≤ jetLength n
  sample_disjoint : ∀ i k, s.Q i = s.Q k → s.a i < jetLength n → s.a i = s.a k → i=k
  mixed : ∀ i ∈ band n true, ∀ k, s.Q k = gateKind i → s.d i < jetLength n → s.d i ≠ s.a k
  neg_lower : ∀ i ∈ band n false, s.d i < negCap n (radialFloor i) → jetLength n ≤ s.d i
  neg_disjoint : ∀ i ∈ band n false, ∀ k ∈ band n false,
    s.d i = s.d k → s.d i < negCap n (radialFloor i) → s.d k < negCap n (radialFloor k) → i=k

def rightTax (n : ℕ) (q : Col n) : ℝ := if side q then tax n (exponent q) else 0

def entryCost (s : Assignment n) : Row n → Col n → ℝ
  | .inl (.inl i), q =>
      if i.1.val.1.positive then starDualCost i (s.d i)
      else 289*(radial i)^2/4 + rightTax n q -
        loss n (radialFloor i) (s.d i) - highGain n (radialFloor i) (exponent q)
  | .inl (.inr i), _ => sampleCost i (s.Q i) (s.a i)
  | .inr (.inl t), q => fee n t.val + rightTax n q - highGain n n (exponent q)
  | .inr (.inr t), q => -tailGain n t.val (exponent q)

open Filter
def entryCostGoal : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∀ s : Assignment n, Valid s → ∀ z : Pick n,
    (∑ i, entryCost s i (z i)) ≤ baseCost n + ε*(n:ℝ)^3

end FibFrame.Gates
