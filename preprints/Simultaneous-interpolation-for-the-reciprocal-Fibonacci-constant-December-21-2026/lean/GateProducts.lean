module

public import GateRing

@[expose] public section

noncomputable section
open Polynomial FibonacciMass Thin
namespace FibFrame.Gates
open Packed

def hop (pos : Bool) (j : ℕ) : Block O[X] := link primitiveMatrix pos j
def U (pos : Bool) (h : ℕ) : Block O[X] := chain primitiveMatrix pos h

theorem U_zero (pos : Bool) : U pos 0 = Block.eye := by rw [U,chain]

theorem U_step (pos : Bool) (h : ℕ) : U pos (h+1) = (U pos h).mul (hop pos h) :=
  by rw [U,chain];rfl

theorem U_forward (h : ℕ) :
    (U true (h+1)).map advance = primitiveMatrix.mul (U true h) := chain_forward _ _

theorem U_reverse (h : ℕ) :
    U false (h+1) = primitiveMatrix.adj.mul ((U false h).map advance) := chain_reverse _ _

theorem U_forward_eval {R : Type*} [CommRing R] (f : O →+* R) (x : R) (h : ℕ) :
    (U true (h+1)).map (eval₂RingHom f (f t*x)) =
      (primitiveMatrix.map (eval₂RingHom f x)).mul ((U true h).map (eval₂RingHom f x)) :=
  chain_forward_eval _ _ _ _

theorem U_reverse_eval {R : Type*} [CommRing R] (f : O →+* R) (x : R) (h : ℕ) :
    (U false (h+1)).map (eval₂RingHom f x) =
      (primitiveMatrix.map (eval₂RingHom f x)).adj.mul
        ((U false h).map (eval₂RingHom f (f t*x))) :=
  chain_reverse_eval _ _ _ _

end FibFrame.Gates
