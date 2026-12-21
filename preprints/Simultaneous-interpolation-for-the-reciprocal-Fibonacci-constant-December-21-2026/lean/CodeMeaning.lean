module

public import RawCode
public import Block

@[expose] public section

/- The polynomial computation specializes to the exact row walk in any
commutative ring. These equations make sense with no inverses in the target. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace FibFrame

namespace Block
variable {R : Type*} [CommRing R]

omit [CommRing R] in
theorem ext_parts {M N : Block R} (a : M.a = N.a) (b : M.b = N.b)
    (c : M.c = N.c) (d : M.d = N.d) : M = N := by
  cases M; cases N; congr

theorem scale_mul (M N : Block R) (a b : R) :
    (M.scale a).mul (N.scale b) = (M.mul N).scale (a*b) := by
  apply ext_parts <;> simp only [mul,scale] <;> ring

@[simp] theorem scale_one (M : Block R) : M.scale 1 = M := by
  cases M; simp [scale]

theorem scale_scale (M : Block R) (a b : R) :
    (M.scale a).scale b = M.scale (b*a) := by
  simp [scale,mul_assoc]

end Block

namespace Packed
open Code
variable {R : Type*} [CommRing R]

def Code.run (r : O →+* R) (x : R) (p : Code) : R := eval₂RingHom r x p.poly
def Four.run (r : O →+* R) (x : R) (M : Four) : Block R :=
  ⟨M.a.run r x,M.b.run r x,M.c.run r x,M.d.run r x⟩
def Four.poly (M : Four) : Block O[X] :=
  ⟨M.a.poly,M.b.poly,M.c.poly,M.d.poly⟩

section
variable (r : O →+* R) (x : R)
@[simp] theorem run_const (z : O) : (const z).run r x = r z := by simp [run]
@[simp] theorem run_term (n : ℕ) : (term n).run r x = x^n := by simp [run]
@[simp] theorem run_zero : (0 : Code).run r x = 0 := by simp [run]
@[simp] theorem run_one : (1 : Code).run r x = 1 := by simp [run]
@[simp] theorem run_add (p q : Code) : (p+q).run r x = p.run r x + q.run r x :=
  map_add (eval₂RingHom r x) _ _
@[simp] theorem run_sub (p q : Code) : (p-q).run r x = p.run r x - q.run r x :=
  map_sub (eval₂RingHom r x) _ _
@[simp] theorem run_neg (p : Code) : (-p).run r x = -p.run r x := map_neg (eval₂RingHom r x) _
@[simp] theorem run_mul (p q : Code) : (p*q).run r x = p.run r x * q.run r x :=
  map_mul (eval₂RingHom r x) _ _

theorem Four.run_mul (M N : Four) :
    (M.mul N).run r x = (M.run r x).mul (N.run r x) := by
  simp [Four.mul,Four.run,Block.mul]

theorem Four.run_det (M : Four) : M.det.run r x = (M.run r x).det := by
  simp [Four.det,Four.run,Block.det]

theorem Four.run_eq (M : Four) : M.run r x = M.poly.map (eval₂RingHom r x) := rfl
end

structure Specializes (r : O →+* R) (x δ : R) (w : Values R) : Prop where
  fib : ∀ i j, x^i * δ * w.fib i j = r alpha ^ j * x^(i+i) - r beta ^ j
  lucas : ∀ i j, x^i * w.lucas i j = r alpha ^ j * x^(i+i) + r beta ^ j

namespace Specializes
variable {r : O →+* R} {x δ : R} {w : Values R}
    (h : Specializes r x δ w)

include h

theorem run_F (i j k : ℕ) (hi : i ≤ k) :
    (F i j k).run r x = x^k * δ * w.fib i j := by
  simp only [F,run_sub,run_mul,run_const,run_term,map_pow]
  rw [show k+i=(i+i)+(k-i) by omega, pow_add, ← mul_assoc,← sub_mul,
    ← h.fib, mul_right_comm _ (w.fib i j), mul_right_comm _ δ,← pow_add,
    Nat.add_sub_of_le hi]

theorem run_L (i j k : ℕ) (hi : i ≤ k) :
    (L i j k).run r x = x^k * w.lucas i j := by
  simp only [L,run_add,run_mul,run_const,run_term,map_pow]
  rw [show k+i=(i+i)+(k-i) by omega, pow_add, ← mul_assoc,← add_mul,
    ← h.lucas, mul_right_comm,← pow_add,Nat.add_sub_of_le hi]

theorem run_edge (i : ℕ) : (edge i).run r x = (w.edge i).scale (x^21 * δ) := by
  apply Block.ext_parts <;>
    simp only [Four.run,edge,Values.edge,Block.scale,run_neg,run_mul,run_add,
      run_const,run_term,map_pow,map_neg,map_one,h.run_F 8 _ 14 (by decide),
      h.run_F 14 _ 14 le_rfl,h.run_F 6 _ 21 (by decide),h.run_L 7 _ 7 le_rfl] <;> ring

theorem run_edges (i : ℕ) : (edges i).run r x = (w.edges i).scale ((x^21 * δ)^i) := by
  induction i with
  | zero => simp [edges,Values.edges,Four.eye,Four.run,Block.eye]
  | succ i ih =>
    rw [edges,Four.run_mul,h.run_edge,ih,Block.scale_mul,Values.edges,pow_succ' (x^21*δ) i]

theorem run_Y (j k : ℕ) (hk : 8 ≤ k) : (Y j k).run r x = x^k * δ * w.Y j :=
  h.run_F 8 _ k hk

theorem run_B (j k : ℕ) (hk : 7 ≤ k) : (B j k).run r x = x^k * δ * w.B j :=
  h.run_F 7 _ k hk

theorem run_Z (j k : ℕ) (hk : 14 ≤ k) : (Z j k).run r x = x^k * δ * w.Z j := by
  rw [Z,run_add,h.run_F 14 _ k hk,h.run_F 1 _ k (by omega),Values.Z,mul_add]

theorem run_advance (j : ℕ) :
    (advance j).run r x = (w.advance j).scale (x^14 * δ) := by
  apply Block.ext_parts <;>
    simp only [advance,Four.run,Values.advance,Block.scale,run_zero,run_neg,
      h.run_Y _ 14 (by decide),h.run_B _ 14 (by decide),h.run_Z _ 14 le_rfl] <;> ring

theorem run_finish : finish.run r x = w.finish.scale (x^29 * δ^2) := by
  apply Block.ext_parts <;>
    simp only [finish,Four.run,Values.finish,Block.scale,run_neg,run_add,run_mul,run_sub,
      h.run_Y _ 14 (by decide),h.run_Y _ 15 (by decide),h.run_Y _ 8 le_rfl,
      h.run_B _ 14 (by decide),h.run_B _ 15 (by decide),h.run_Z _ 14 le_rfl,
      h.run_Z _ 15 (by decide),h.run_L 7 _ 7 le_rfl] <;> ring

theorem run_tail : tail.run r x = w.tail.scale (x^57 * δ^4) := by
  rw [tail,Four.run_mul,Four.run_mul,h.run_finish,h.run_advance,h.run_advance,Block.scale_mul,
    Block.scale_mul,Values.tail]
  congr 1
  ring

theorem run_raw : raw.run r x = w.transfer.scale (x^309 * δ^16) := by
  rw [raw,Four.run_mul,h.run_tail,h.run_edges,Block.scale_mul,Values.transfer]
  congr 1
  ring

theorem run_scalar : scalar.run r x =
    (x^14 * δ^2 * w.extra) * ((x^4-r q)*(x^4-r q^3)*(x^2+r q)*(x^2+r q^2)) := by
  simp only [scalar,extra,common,run_mul,run_sub,run_add,run_term,run_const,map_pow,
    h.run_F 7 _ 7 le_rfl,Values.extra]
  rw [show x^7 * δ * w.fib 7 13 * (x^7 * δ * w.fib 7 14) =
    x^14 * δ^2 * (w.fib 7 13 * w.fib 7 14) by ring]

end Specializes
end Packed
end FibFrame
