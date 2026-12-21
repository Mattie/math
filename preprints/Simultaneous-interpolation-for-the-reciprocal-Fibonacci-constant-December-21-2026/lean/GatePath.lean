module

public import GateProducts
public import IndexPrimitiveProduct

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial
namespace FibFrame.Gates
open Packed

variable {R : Type*} [CommRing R]
theorem eval_scaled (f : O →+* R) (x z : R) (k : O) (he : f k = z) :
    (eval₂RingHom f x).comp (compRingHom (C k*X)) = eval₂RingHom f (z*x) := by
  apply Polynomial.ringHom_ext
  · intro y
    simp
  · simp [he]

theorem U_forward_path (f : O →+* R) (x : R) (h : ℕ) :
    (U true h).map (eval₂RingHom f (f t ^ h*x)) =
      indexBlockProduct (fun j => primitiveMatrix.map (eval₂RingHom f (f t ^ j*x))) h := by
  induction h with
  | zero => rw [U_zero,Block.map_eye,indexBlockProduct]
  | succ h ih =>
    rw [pow_succ',mul_assoc,U_forward_eval,ih,indexBlockProduct]

theorem U_reverse_path (f : O →+* R) (x : R) (h : ℕ) :
    (U false h).map (eval₂RingHom f x) =
      (indexBlockProduct (fun j => primitiveMatrix.map (eval₂RingHom f (f t ^ j*x))) h).adj := by
  induction h with
  | zero => rw [U_zero,Block.map_eye,indexBlockProduct,Block.adj_eye]
  | succ h ih =>
    rw [U_step,Block.map_mul,ih,indexBlockProduct,Block.adj_mul]
    have hj : hop false h = (primitiveMatrix.map (compRingHom (C (t^h)*X))).adj := rfl
    rw [hj,Block.map_adj,Block.map_map,eval_scaled f x _ _ (map_pow f t h)]

end FibFrame.Gates
