module

public import CodeMeaning
public import CheckA
public import CheckB
public import CheckC
public import CheckD
public import PrimitiveDet

@[expose] public section

/- The common factors are removed integrally. All four divisions and
the remaining determinant have independent kernel-checked identities. -/
set_option autoImplicit false
open Polynomial
noncomputable section
namespace FibFrame.Packed

def primitiveMatrix : Block O[X] := primitiveCode.poly

theorem primitive_identity : raw.poly = primitiveMatrix.scale scalar.poly :=
  Block.ext_parts checkA checkB checkC checkD

theorem primitive_det :
    common.poly ^ 2 * primitiveMatrix.det =
      X^389 * (L 1 1 1).poly * (interval 6 1 12).poly * (interval 8 2 16).poly :=
  primitive_det_code

theorem Specializes.primitive_eval {R : Type*} [CommRing R]
    {r : O →+* R} {x δ : R} {w : Values R} (h : Specializes r x δ w) :
    w.transfer.scale (x^309 * δ^16) =
      (primitiveMatrix.map (eval₂RingHom r x)).scale
        ((x^14 * δ^2 * w.extra) * ((x^4-r q)*(x^4-r q^3)*(x^2+r q)*(x^2+r q^2))) := by
  rw [← h.run_raw,Four.run_eq,primitive_identity,Block.map_scale,← h.run_scalar]
  rfl

theorem run_primitive {R : Type*} [CommRing R] (r : O →+* R) (x : R) :
    raw.run r x = (primitiveMatrix.map (eval₂RingHom r x)).scale (scalar.run r x) := by
  rw [Four.run_eq, primitive_identity, Block.map_scale]
  rfl

end FibFrame.Packed
