module

public import IndexDeepBand
public import IndexDeepCancel

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

/-- Valuation of a divided coordinate at a lifted root. -/
def IndexDeepCharged {N : ℕ} (b : Fin N → Cell) (i : Fin N) (p e d : ℕ) (a : IndexLabel)
    (k : ℕ) (hk : k ≤ 2*(2*e)) : Prop :=
  ∀ x : IndexMoreRing p e d,
    indexMoreOne p e d x = (indexRootPoint p e d a.1 a.2 : IndexRootRing p e d) →
    (indexGate (b i)).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0 →
    ∀ (A : Packed.O[X] × Packed.O[X]) (Y : Packed.O[X]),
      (∀ j : Fin N, j < i → indexOutput b A j = 0) →
      indexPrior b i * Y = indexOut (b i) A →
      indexMoreReduce p (2*(2*e)) k d hk (Y.eval₂ (indexRootReduce p (2*(2*e)) d) x) = 0

def IndexFourthCharged {N : ℕ} (b : Fin N → Cell) (i : Fin N) (p e d : ℕ) (a : IndexLabel) :=
  IndexDeepCharged b i p e d a (4*e) (by omega)

end FibFrame.Gates
