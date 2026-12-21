module

public import IndexPrimitiveMod
public import IndexLaurentTransport

@[expose] public section

noncomputable section
open Polynomial

namespace FibFrame
variable {R : Type*} [CommRing R]

def indexBlockProduct (M : ℕ → Block R) : ℕ → Block R
  | 0 => Block.eye
  | n+1 => (M n).mul (indexBlockProduct M n)

theorem indexBlockProduct_scale (M : ℕ → Block R) (c : ℕ → R)
    (h : ∀ i, IsUnit (c i)) (n : ℕ) :
    ∃ u : R, IsUnit u ∧ indexBlockProduct (fun i => (M i).scale (c i)) n =
      (indexBlockProduct M n).scale u := by
  induction n with
  | zero => exact ⟨1, isUnit_one, by simp [indexBlockProduct]⟩
  | succ n ih =>
    obtain ⟨u, hu, h₀⟩ := ih
    refine ⟨c n*u, (h n).mul hu, ?_⟩
    rw [indexBlockProduct, h₀, Block.scale_mul, indexBlockProduct]

theorem indexRaw_eq_scaledPrimitive (f : Packed.O →+* R) (x δ : Rˣ) (w : Values R)
    (hs : Packed.Specializes f (x : R) (δ : R) w)
    (hG : IsUnit
      (((x : R)^4-f Packed.q)*((x : R)^4-f Packed.q^3)*
        ((x : R)^2+f Packed.q)*((x : R)^2+f Packed.q^2)))
    (he : IsUnit w.extra) :
    ∃ u : R, IsUnit u ∧ w.transfer =
      (Packed.primitiveMatrix.map (eval₂RingHom f (x : R))).scale u := by
  let D : R := (x : R)^14 * (δ : R)^2 * w.extra *
    (((x : R)^4-f Packed.q)*((x : R)^4-f Packed.q^3)*
        ((x : R)^2+f Packed.q)*((x : R)^2+f Packed.q^2))
  have hD : IsUnit D := (((x.isUnit.pow 14).mul (δ.isUnit.pow 2)).mul he).mul hG
  let a : Rˣ := x^309 * δ^16
  have hid := hs.primitive_eval
  change w.transfer.scale (a : R) =
    (Packed.primitiveMatrix.map (eval₂RingHom f (x : R))).scale D at hid
  refine ⟨(↑(a⁻¹) : R)*D, (a⁻¹).isUnit.mul hD, ?_⟩
  have h := congrArg (Block.scale (↑(a⁻¹) : R)) hid
  simpa only [Block.scale_scale, Units.inv_mul, Block.scale_one] using h

/-- Unit normalizations can be removed after multiplying all transfers,
even when several singular steps make individual inverses unavailable. -/
theorem indexPrimitiveProduct_zero (f : Packed.O →+* R) (x : ℕ → Rˣ) (δ : Rˣ)
    (w : ℕ → Values R) (n : ℕ)
    (hs : ∀ i, Packed.Specializes f (x i : R) (δ : R) (w i))
    (hG : ∀ i, IsUnit
      (((x i : R)^4-f Packed.q)*((x i : R)^4-f Packed.q^3)*
        ((x i : R)^2+f Packed.q)*((x i : R)^2+f Packed.q^2)))
    (he : ∀ i, IsUnit (w i).extra)
    (hz : indexBlockProduct (fun i => (w i).transfer) n = indexZeroBlock) :
    indexBlockProduct (fun i => Packed.primitiveMatrix.map (eval₂RingHom f (x i : R))) n =
      indexZeroBlock := by
  choose c hc hscale using fun i => indexRaw_eq_scaledPrimitive f (x i) δ (w i) (hs i) (hG i) (he i)
  let M := fun i => Packed.primitiveMatrix.map (eval₂RingHom f (x i : R))
  have heq : (fun i => (w i).transfer) = fun i => (M i).scale (c i) := funext hscale
  obtain ⟨u, hu, hh⟩ := indexBlockProduct_scale M c hc n
  rw [heq, hh] at hz
  exact (indexBlock_scale_zero_iff _ _ hu).mp hz


/-- Match the two products when the unit tests are known only on the
strides actually used. -/
theorem indexPrimitiveProduct_factor (f : Packed.O →+* R) (x : ℕ → Rˣ) (δ : Rˣ)
    (w : ℕ → Values R) (n : ℕ)
    (hs : ∀ i < n, Packed.Specializes f (x i : R) (δ : R) (w i))
    (hG : ∀ i < n, IsUnit
      (((x i : R)^4-f Packed.q)*((x i : R)^4-f Packed.q^3)*
        ((x i : R)^2+f Packed.q)*((x i : R)^2+f Packed.q^2)))
    (he : ∀ i < n, IsUnit (w i).extra) :
    ∃ u : R, IsUnit u ∧
      indexBlockProduct (fun i => (w i).transfer) n =
        (indexBlockProduct (fun i => Packed.primitiveMatrix.map (eval₂RingHom f (x i : R))) n).scale u := by
  induction n with
  | zero => exact ⟨1,isUnit_one,by simp [indexBlockProduct]⟩
  | succ n ih =>
    have H (i : ℕ) (hi : i < n) : i < n+1 := by omega
    obtain ⟨u,hu,hu'⟩ := ih (fun i hi => hs i (H i hi)) (fun i hi => hG i (H i hi))
      (fun i hi => he i (H i hi))
    obtain ⟨v,hv,hv'⟩ := indexRaw_eq_scaledPrimitive f (x n) δ (w n)
      (hs n (by omega)) (hG n (by omega)) (he n (by omega))
    refine ⟨v*u,hv.mul hu,?_⟩
    rw [indexBlockProduct,hv',hu',Block.scale_mul,indexBlockProduct]
end FibFrame
