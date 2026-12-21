module

public import StrongOverlapDense
public import StrongOverlapBase

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciPrimary FibonacciSort
open FibonacciSpacing.Numeric
variable {n : ℕ}

theorem dense_conv_exponent_eq (z : Pick n) (t : Fin (jetLength n)) :
    convExponent z t = exponent (z (.inr (.inr t))) := rfl

end FibFrame.Gates
