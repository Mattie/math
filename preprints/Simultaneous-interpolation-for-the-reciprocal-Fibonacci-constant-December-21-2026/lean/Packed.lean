module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/- A single evaluation at an integer larger than every coefficient
certifies a polynomial identity in the integral golden order. -/
set_option autoImplicit false
open Polynomial
noncomputable section
namespace FibFrame.Packed

abbrev O := QuadraticAlgebra ℤ 1 1

def size (x : O) := x.re.natAbs + 2 * x.im.natAbs

@[simp] theorem size_zero : size 0 = 0 := rfl
@[simp] theorem size_one : size 1 = 1 := rfl
@[simp] theorem size_neg (x : O) : size (-x) = size x := by simp [size]

theorem size_pos {x : O} (hx : x ≠ 0) : 1 ≤ size x := by
  by_contra! h
  apply hx
  unfold size at h
  exact QuadraticAlgebra.ext (show x.re = 0 by omega) (show x.im = 0 by omega)

theorem size_add (x y : O) : size (x+y) ≤ size x + size y := by
  simp only [size,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  have hr := Int.natAbs_add_le x.re y.re
  have hi := Int.natAbs_add_le x.im y.im
  omega

theorem size_sub (x y : O) : size (x-y) ≤ size x + size y := by
  rw [sub_eq_add_neg]
  simpa only [size_neg] using size_add x (-y)

theorem size_mul (x y : O) : size (x*y) ≤ size x * size y := by
  simp only [size,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,one_mul]
  have hr := Int.natAbs_add_le (x.re*y.re) (x.im*y.im)
  have hi := Int.natAbs_add_le (x.re*y.im + x.im*y.re) (x.im*y.im)
  have hs := Int.natAbs_add_le (x.re*y.im) (x.im*y.re)
  simp only [Int.natAbs_mul] at hr hi hs
  linarith only [hr, hi, hs, Nat.zero_le (x.im.natAbs*y.im.natAbs)]

theorem size_nat_mul (n : ℕ) (x : O) : size ((n:O)*x) = n*size x := by
  simp [size, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, Int.natAbs_mul]
  ring

theorem size_sum {ι : Type*} (s : Finset ι) (t : ι → O) :
    size (∑ i ∈ s, t i) ≤ ∑ i ∈ s, size (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (size_add _ _).trans (Nat.add_le_add_left ih _)

structure Bound (p : O[X]) (d c : ℕ) : Prop where
  deg : p.natDegree ≤ d
  val : ∀ n, size (p.coeff n) ≤ c

variable {p q : O[X]} {d e c b : ℕ}

theorem Bound.add (hp : Bound p d c) (hq : Bound q e b) :
    Bound (p+q) (max d e) (c+b) where
  deg := natDegree_add_le_of_le hp.deg hq.deg
  val n := by rw [coeff_add]; exact (size_add _ _).trans (Nat.add_le_add (hp.val n) (hq.val n))

theorem Bound.sub (hp : Bound p d c) (hq : Bound q e b) :
    Bound (p-q) (max d e) (c+b) where
  deg := natDegree_sub_le_of_le hp.deg hq.deg
  val n := by rw [coeff_sub]; exact (size_sub _ _).trans (Nat.add_le_add (hp.val n) (hq.val n))

theorem Bound.mul (hp : Bound p d c) (hq : Bound q e b) :
    Bound (p*q) (d+e) ((d+e+1)*(c*b)) where
  deg := natDegree_mul_le.trans (Nat.add_le_add hp.deg hq.deg)
  val n := by
    by_cases h : n ≤ d+e
    · rw [coeff_mul]
      refine (size_sum _ _).trans ((Finset.sum_le_sum
        (g := fun _ => c*b) fun i _ => (size_mul _ _).trans
          (Nat.mul_le_mul (hp.val i.1) (hq.val i.2))).trans ?_)
      rw [Finset.sum_const,Finset.Nat.card_antidiagonal,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
        (natDegree_mul_le.trans (Nat.add_le_add hp.deg hq.deg)) (lt_of_not_ge h)),size_zero]
      exact Nat.zero_le _

theorem Bound.zero_of_eval {N : ℕ} (hp : Bound p d c) (hs : c < N)
    (he : p.eval (N:O) = 0) : p = 0 := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot p (N:O) from he)
  have hw (z : O) (hz : size (0 - (N:O)*z) ≤ c) : z = 0 := by
    rw [zero_sub,size_neg,size_nat_mul] at hz
    by_contra hn
    exact hs.not_ge ((Nat.le_mul_of_pos_right N (size_pos hn)).trans hz)
  have hq (n : ℕ) : q.coeff n = 0 := by
    induction n with
    | zero =>
      apply hw
      have h := hp.val 0
      rwa [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul] at h
    | succ n ih =>
      apply hw
      have h := hp.val (n+1)
      rwa [sub_mul,coeff_sub,coeff_X_mul,ih,coeff_C_mul] at h
  rw [show q = 0 by ext n <;> rw [hq,coeff_zero],mul_zero]

theorem Bound.eq_of_eval {N : ℕ} (hp : Bound p d c) (hq : Bound q e b)
    (hs : c+b < N) (he : p.eval (N:O) = q.eval (N:O)) : p = q := by
  exact sub_eq_zero.mp ((hp.sub hq).zero_of_eval hs (by rw [eval_sub,he,sub_self]))

end FibFrame.Packed
