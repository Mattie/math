module

public import IndexMoreValuation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

/-- A second charge checked on the same lifted root as the other
4e-ring evaluations, with output precision 2e. -/
def IndexEndDoubleCharged {N : ℕ} (b : Fin N → Cell) (i : Fin N)
    (p e d : ℕ) (a : IndexLabel) : Prop :=
  ∀ x : IndexMoreRing p e d,
    indexMoreOne p e d x = (indexRootPoint p e d a.1 a.2 : IndexRootRing p e d) →
    (indexGate (b i)).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0 →
    ∀ (A : Packed.O[X] × Packed.O[X]) (Y : Packed.O[X]),
      (∀ j : Fin N, j < i → indexOutput b A j = 0) →
      indexPrior b i * Y = indexOut (b i) A →
      indexMoreTwo p e d (Y.eval₂ (indexRootReduce p (2*(2*e)) d) x) = 0

end FibFrame.Gates
