module

public import GatePath
public import IndexGateNest

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial
namespace FibFrame.Gates
open Packed

def indexTail (pos : Bool) (h : ℕ) : ℕ → Block O[X]
  | 0 => Block.eye
  | n+1 => (indexTail pos h n).mul (hop pos (h+n))

theorem indexU_factor (pos : Bool) (h n : ℕ) :
    U pos (h+n) = (U pos h).mul (indexTail pos h n) := by
  induction n with
  | zero => simp [indexTail]
  | succ n ih => rw [Nat.add_succ,U_step,ih,indexTail,Block.mul_assoc]

variable {R : Type*} [CommRing R]

theorem indexTail_reverse (f : O →+* R) (x : R) (h n : ℕ) :
    (indexTail false h n).map (eval₂RingHom f x) =
    (indexBlockProduct (fun j => primitiveMatrix.map
      (eval₂RingHom f (f t ^ j*(f t ^ h*x)))) n).adj := by
  induction n with
  | zero => rw [indexTail,indexBlockProduct,Block.adj_eye,Block.map_eye]
  | succ n ih =>
    rw [indexTail,Block.map_mul,ih,indexBlockProduct,Block.adj_mul]
    have hj : hop false (h+n) =
      (primitiveMatrix.map (compRingHom (C (t^(h+n))*X))).adj := rfl
    rw [hj,Block.map_adj,Block.map_map,eval_scaled f x _ _ (map_pow f t _),pow_add]
    congr 3
    ring

theorem indexTail_forward_hop (f : O →+* R) (x : R) (h n j : ℕ) :
    (hop true (h+n)).map (eval₂RingHom f (f t ^ (h+n+1+j)*x)) =
      primitiveMatrix.map (eval₂RingHom f (f t ^ j*x)) := by
  have hj : hop true (h+n) =
    primitiveMatrix.map (compRingHom (C (q^(h+n+1))*X)) := rfl
  rw [hj,Block.map_map,eval_scaled _ _ _ _ (map_pow f q _)]
  have hz : f q * f t = 1 := by
    rw [← map_mul,mul_comm,show t*q=1 from q_inverse,map_one]
  have harg : f q ^ (h+n+1) * (f t ^ (h+n+1+j) * x) = f t ^ j * x := by
    rw [pow_add (f t) (h+n+1) j]
    calc
      _ = (f q ^ (h+n+1) * f t ^ (h+n+1)) * (f t ^ j * x) := by ring
      _ = _ := by rw [← mul_pow,hz,one_pow,one_mul]
  rw [harg]

theorem indexTail_forward (f : O →+* R) (x : R) (h n : ℕ) :
    (indexTail true h n).map (eval₂RingHom f (f t ^ (h+n)*x)) =
      indexBlockProduct (fun j => primitiveMatrix.map (eval₂RingHom f (f t ^ j*x))) n := by
  induction n generalizing x with
  | zero => rw [indexTail,indexBlockProduct,Block.map_eye]
  | succ n ih =>
    have hh := indexTail_forward_hop f x h n 0
    rw [Nat.add_zero,pow_zero,one_mul] at hh
    rw [Nat.add_succ,indexTail,Block.map_mul,hh]
    rw [pow_succ,mul_assoc,ih]
    have h' (j : ℕ) : f t ^ j * (f t * x) = f t ^ (j+1) * x := by
      rw [pow_succ,mul_assoc]
    simp only [h']
    clear hh ih h
    induction n with
    | zero => simp [indexBlockProduct]
    | succ n ih =>
      rw [indexBlockProduct,indexBlockProduct,Block.mul_assoc,ih]

end FibFrame.Gates
