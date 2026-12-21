module

public import EntryCost
public import StrongOverlapTaylor

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Filter Finset
open FibonacciSpacing.Numeric
variable {n : ℕ}

def strongEntryCost (s : Assignment n) (z : Pick n) : Row n → Col n → ℝ
  | .inl (.inl i), q =>
      if i.1.val.1.positive then starDualCost i (s.d i)
      else 289*(radial i)^2/4 + rightTax n q -
        loss n (radialFloor i) (s.d i) - strongHighGain n (radialFloor i) (exponent q)
  | .inl (.inr i), _ => sampleCost i (s.Q i) (s.a i)
  | .inr (.inl t), q => fee n t.val + rightTax n q - strongHighGain n n (exponent q) - omittedLeftDebit z t
  | .inr (.inr t), q => -tailGain n t.val (exponent q)

open Filter
end FibFrame.Gates
