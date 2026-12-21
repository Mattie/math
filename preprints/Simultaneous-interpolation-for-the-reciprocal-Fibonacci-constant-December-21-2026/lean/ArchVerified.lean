module

public import StrongOverlapPairBase
public import IndividualEntries
public import LevelAggregate
public import ArchGoal

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

open Filter

theorem verified_base : baseGoal := joint_verified_base

theorem verified_arch : archGoal := arch_of_base verified_base

theorem bound_of_cross (hx : crossGoal) :
    Irrational sumFib ∧
    (⨆ w : ℝ, ⨆ (_ : Exceptional sumFib w), (w : EReal)) ≤ ((Numeric.ν : ℝ) : EReal) :=
  bound_of_base hx verified_base

end FibFrame.Gates
