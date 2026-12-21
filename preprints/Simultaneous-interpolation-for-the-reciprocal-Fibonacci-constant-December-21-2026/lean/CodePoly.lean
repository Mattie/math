module

public import Packed

@[expose] public section

set_option autoImplicit false
open Polynomial
noncomputable section
namespace FibFrame.Packed

def width : ℕ := 1024
def radix : ℕ := 1 <<< width

/-- Arithmetic on a polynomial and a compact exact check of its expansion.
The capacity estimate applies to each coefficient separately. -/
structure Code where
  poly : O[X]
  degree : ℕ
  bound : ℕ
  value : O
  safe : Bound poly degree bound
  eval : poly.eval (radix:O) = value

namespace Code

def const (z : O) : Code where
  poly := C z
  degree := 0
  bound := size z
  value := z
  safe := ⟨by simp, fun n => by rw [coeff_C]; split <;> simp⟩
  eval := eval_C

def term (n : ℕ) : Code where
  poly := X^n
  degree := n
  bound := 1
  value := ((1 <<< (width*n) : ℕ) : O)
  safe := ⟨by simp,fun i => by rw [coeff_X_pow]; split <;> simp⟩
  eval := by rw [eval_pow,eval_X,radix,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,
    one_mul,pow_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow]

instance : Zero Code := ⟨const 0⟩
instance : One Code := ⟨const 1⟩
instance : Add Code := ⟨fun p q =>
  ⟨p.poly+q.poly,max p.degree q.degree,p.bound+q.bound,p.value+q.value,
    p.safe.add q.safe, by rw [eval_add,p.eval,q.eval]⟩⟩
instance : Sub Code := ⟨fun p q =>
  ⟨p.poly-q.poly,max p.degree q.degree,p.bound+q.bound,p.value-q.value,
    p.safe.sub q.safe, by rw [eval_sub,p.eval,q.eval]⟩⟩
instance : Neg Code := ⟨fun p =>
  ⟨-p.poly,p.degree,p.bound,-p.value,
    ⟨by rw [natDegree_neg]; exact p.safe.deg,
      fun i => by rw [coeff_neg,size_neg];exact p.safe.val i⟩,
    by rw [eval_neg,p.eval]⟩⟩
instance : Mul Code := ⟨fun p q =>
  ⟨p.poly*q.poly,p.degree+q.degree,(p.degree+q.degree+1)*(p.bound*q.bound),
    p.value*q.value,p.safe.mul q.safe,by rw [eval_mul,p.eval,q.eval]⟩⟩

@[simp] theorem poly_const (z : O) : (const z).poly = C z := rfl
@[simp] theorem poly_term (n : ℕ) : (term n).poly = X^n := rfl
@[simp] theorem poly_zero : (0:Code).poly = 0 := map_zero C
@[simp] theorem poly_one : (1:Code).poly = 1 := map_one C
@[simp] theorem poly_add (p q : Code) : (p+q).poly = p.poly+q.poly := rfl
@[simp] theorem poly_sub (p q : Code) : (p-q).poly = p.poly-q.poly := rfl
@[simp] theorem poly_neg (p : Code) : (-p).poly = -p.poly := rfl
@[simp] theorem poly_mul (p q : Code) : (p*q).poly = p.poly*q.poly := rfl

def agrees (p q : Code) : Bool :=
  decide (p.bound + q.bound < radix) && p.value.re == q.value.re && p.value.im == q.value.im

theorem eq {p q : Code} (h : agrees p q = true) : p.poly = q.poly := by
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq,beq_iff_eq] at h
  apply p.safe.eq_of_eval q.safe h.1.1
  rw [p.eval,q.eval]
  exact QuadraticAlgebra.ext h.1.2 h.2

end Code
end FibFrame.Packed
