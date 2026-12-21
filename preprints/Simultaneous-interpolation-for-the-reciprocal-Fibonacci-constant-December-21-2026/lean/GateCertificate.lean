module

public import GateComponents
public import PrimitiveDet

@[expose] public section

/- Each base modulus occurs once except the two slope-one factors. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates
open Packed Packed.Code

def catalogueProduct : Code := term 389 * const (alpha^231) * product catalogue *
    (term 2-const q) * (term 2-const (q^2))

theorem det_factorization : primitiveCode.det.poly =
    X^389 * C (alpha^231) * (catalogue.map seed).prod *
      (X^2-C q) * (X^2-C (q^2)) := by
  have h : primitiveCode.det.poly = catalogueProduct.poly := Code.eq (by decide +kernel)
  rw [h,catalogueProduct]
  simp only [Code.poly_mul,Code.poly_term,Code.poly_sub,Code.poly_const,product_poly]

end FibFrame.Gates
