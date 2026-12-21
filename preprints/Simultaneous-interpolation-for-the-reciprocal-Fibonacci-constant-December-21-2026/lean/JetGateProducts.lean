module

public import GateProducts
public import JetDirection
public import JetFactorBounds
public import JetProductCore

@[expose] public section

open Polynomial
open scoped BigOperators

namespace FibFrame.Gates

open Packed Thin

variable {K : Type*} [NormedField K]

def gateRow (M : Block K) : (K × K) →ₗ[K] (K × K) :=
  jetMatrixAction M.a M.b M.c M.d

theorem gateRow_mul (M N : Block K) (u : K × K) :
    gateRow (M.mul N) u = gateRow N (gateRow M u) := by
  apply Prod.ext <;>
    simp only [gateRow, Block.mul, jetMatrixAction, LinearMap.coe_mk, AddHom.coe_mk] <;> ring

@[simp] theorem gateRow_eye (u : K × K) : gateRow Block.eye u = u := by
  apply Prod.ext <;> simp [gateRow, Block.eye, jetMatrixAction]

theorem reverse_gate_row (f : O →+* K) (x : K) (i n : ℕ) (u : K × K) :
    jetIterate (fun j => gateRow (primitiveMatrix.map (eval₂RingHom f (jetPoint (f t) x j))).adj)
      i n u = gateRow ((U false n).map (eval₂RingHom f (jetPoint (f t) x i))) u := by
  induction n generalizing i u with
  | zero =>
    rw [jetIterate, LinearMap.id_apply, U_zero]
    simpa only [Block.map, Block.eye, map_one, map_zero] using (gateRow_eye u).symm
  | succ n ih =>
    rw [jetIterate, LinearMap.comp_apply, ih, U_reverse_eval, gateRow_mul, jetPoint_succ]

theorem forward_gate_row (f : O →+* K) (x : K) (hq : f t ≠ 0) (i n : ℕ) (u : K × K) :
    jetIterate (fun j => gateRow (primitiveMatrix.map (eval₂RingHom f (jetPoint (f t)⁻¹ x (j+1)))))
      i n u = gateRow ((U true n).map (eval₂RingHom f (jetPoint (f t)⁻¹ x i))) u := by
  induction n generalizing i u with
  | zero =>
    rw [jetIterate, LinearMap.id_apply, U_zero]
    simpa only [Block.map, Block.eye, map_one, map_zero] using (gateRow_eye u).symm
  | succ n ih =>
    have h : f t * jetPoint (f t)⁻¹ x (i+1) = jetPoint (f t)⁻¹ x i := by
      rw [jetPoint_succ, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    rw [jetIterate, LinearMap.comp_apply, ih, ← h, U_forward_eval, gateRow_mul]


theorem bounded_column_row (v : K × K) (j : ℕ) (hj : j ≤ 16) :
    ‖v.1+(j : K)*v.2‖ ≤ 17*‖v‖ := by
  have hv₁ : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have hv₂ : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  have hcast (n : ℕ) : ‖(n : K)‖ ≤ (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [Nat.cast_succ, norm_one] using (norm_add_le (n : K) 1).trans (add_le_add_left ih ‖(1 : K)‖)
  have hj' : ‖(j : K)‖ ≤ 16 := (hcast j).trans (by exact_mod_cast hj)
  calc
    _ ≤ ‖v.1‖+‖(j : K)*v.2‖ := norm_add_le ..
    _ ≤ ‖v‖+16*‖v‖ := add_le_add hv₁ (by
      rw [norm_mul]
      exact mul_le_mul hj' hv₂ (norm_nonneg _) (by norm_num))
    _ = _ := by ring

end FibFrame.Gates
