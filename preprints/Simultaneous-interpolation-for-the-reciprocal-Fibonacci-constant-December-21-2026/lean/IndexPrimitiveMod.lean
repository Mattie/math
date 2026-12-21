module

public import PrimitiveIdentity
public import IndexBinetPath

@[expose] public section

noncomputable section
open Polynomial

namespace FibFrame

variable {R : Type*} [CommRing R]

/-- Laurent-compatible Values at a modular orbit point. -/
def indexUnitValues (α β δ x : Rˣ) : Values R where
  fib i j := indexFibUnit α β δ x (i : ℤ) (j : ℤ)
  lucas i j := (↑(α^j) : R) * ↑(x^i) + ↑(β^j) * ↑((x⁻¹)^i)

theorem indexUnitValues_specializes (f : Packed.O →+* R) (α β δ x : Rˣ)
    (ha : (α : R) = f Packed.alpha) (hb : (β : R) = f Packed.beta) :
    Packed.Specializes f (x : R) (δ : R) (indexUnitValues α β δ x) := by
  have H (i : ℕ) : (x : R)^i * (↑(x⁻¹) : R)^i = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  constructor
  · intro i j
    simp only [indexUnitValues, indexFibUnit, zpow_natCast, zpow_neg, ← inv_pow,
      Units.val_pow_eq_pow_val]
    rw [show (x : R)^i * δ * (↑(δ⁻¹) *
      ((α : R)^j * (x : R)^i - (β : R)^j * (↑(x⁻¹) : R)^i)) =
      (x : R)^i * ((↑δ : R) * ↑(δ⁻¹)) *
      ((α : R)^j * (x : R)^i - (β : R)^j * (↑(x⁻¹) : R)^i) by ring,
      Units.mul_inv, mul_one, mul_sub, pow_add, ha, hb]
    linear_combination -(f Packed.beta ^ j) * H i
  · intro i j
    simp only [indexUnitValues, Units.val_pow_eq_pow_val]
    rw [mul_add, pow_add, ha, hb]
    linear_combination (f Packed.beta ^ j) * H i

/-- At a nonzero modular orbit point, cancellation of the raw block
implies cancellation of the primitive block when the removed factors
are units in the local ring. -/
theorem indexPrimitive_eval_zero (f : Packed.O →+* R) (α β δ x : Rˣ)
    (ha : (α : R) = f Packed.alpha) (hb : (β : R) = f Packed.beta)
    (hG : IsUnit
      (((x : R)^4-f Packed.q)*((x : R)^4-f Packed.q^3)*
        ((x : R)^2+f Packed.q)*((x : R)^2+f Packed.q^2)))
    (he : IsUnit (indexUnitValues α β δ x).extra)
    (hM : (indexUnitValues α β δ x).transfer = ⟨0,0,0,0⟩) :
    Packed.primitiveMatrix.map (eval₂RingHom f (x : R)) = ⟨0,0,0,0⟩ := by
  have hs := (indexUnitValues_specializes f α β δ x ha hb).primitive_eval
  rw [hM] at hs
  have hu := (((x.isUnit.pow 14).mul (δ.isUnit.pow 2)).mul he).mul hG
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at hs
  have H := congrArg (Block.scale (↑(u⁻¹) : R)) hs.symm
  simp [Block.scale, ← mul_assoc] at H
  exact Block.ext_parts H.1 H.2.1 H.2.2.1 H.2.2.2

end FibFrame
