module

public import CandidateA
public import CandidateD
public import BezU
public import BezV
public import BezH
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.QuadraticAlgebra.AlgHom

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
noncomputable section
open Polynomial

namespace FibFrame.Packed
open Code

def gen71 : O := ⟨-9,1⟩

/-- Only the residual over the golden order is supplied by the generator.
This identity, including every digit of both polynomials, is kernel checked. -/
theorem bezout_identity :
    bezU.poly*candidateA.poly + bezV.poly*candidateD.poly = 1 + C gen71 * bezH.poly := by
  rw [← Code.poly_one]
  exact Code.eq (p := bezU*candidateA + bezV*candidateD) (q := 1 + const gen71 * bezH)
    (by decide +kernel)

def residue71 : O →+* ZMod 71 :=
  (QuadraticAlgebra.lift ⟨9,by simp only [one_smul]; decide +kernel⟩).toRingHom

theorem zero_gen71 : residue71 gen71 = 0 := by
  change (-9:ℤ) • (1 : ZMod 71) + (1:ℤ) • (9 : ZMod 71) = 0
  simp

theorem coprime_residue :
    IsCoprime (candidateA.poly.map residue71) (candidateD.poly.map residue71) := by
  refine ⟨bezU.poly.map residue71,bezV.poly.map residue71,?_⟩
  rw [← Polynomial.map_mul,← Polynomial.map_mul,← Polynomial.map_add,bezout_identity,
    Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,map_C,zero_gen71,C_0,zero_mul,add_zero]

end FibFrame.Packed
