module

public import IndexPrimitiveProduct
public import IndexDual

@[expose] public section

noncomputable section
open Polynomial

namespace FibFrame
variable {R : Type*} [CommRing R]

/-- Retain the two extra slope-seven factors explicitly. The scalar
factor multiplying them remains a unit even at a double crossing. -/
theorem indexRaw_scaled_with_extra (f : Packed.O →+* R) (x δ : Rˣ) (w : Values R)
    (hs : Packed.Specializes f (x : R) (δ : R) w)
    (hG : IsUnit
      (((x : R)^4-f Packed.q)*((x : R)^4-f Packed.q^3)*
        ((x : R)^2+f Packed.q)*((x : R)^2+f Packed.q^2))) :
    ∃ u : R, IsUnit u ∧ w.transfer =
      (Packed.primitiveMatrix.map (eval₂RingHom f (x : R))).scale (u*w.extra) := by
  let G := ((x : R)^4-f Packed.q)*((x : R)^4-f Packed.q^3)*
      ((x : R)^2+f Packed.q)*((x : R)^2+f Packed.q^2)
  let v : Rˣ := x^309 * δ^16
  have H := congrArg (Block.scale (↑(v⁻¹) : R)) hs.primitive_eval
  refine ⟨(↑(v⁻¹) : R) * (x : R)^14 * (δ : R)^2 * G,
    (((v⁻¹).isUnit.mul (x.isUnit.pow 14)).mul (δ.isUnit.pow 2)).mul hG, ?_⟩
  rw [Block.scale_scale, Block.scale_scale] at H
  change w.transfer.scale ((↑(v⁻¹) : R) * ↑v) = _ at H
  rw [Units.inv_mul, Block.scale_one] at H
  convert H using 2
  ring

/-- Including the extra factors turns the denominator into all fourteen
slope-seven factors in each stride. -/
theorem indexDenProd_fourteen (w : Values R) :
    w.denProd 12 * w.extra = w.denProd 14 := by
  change w.denProd 12 * (w.fib 7 13*w.fib 7 14) = w.fib 7 14*(w.fib 7 13*w.denProd 12)
  ring

end FibFrame
