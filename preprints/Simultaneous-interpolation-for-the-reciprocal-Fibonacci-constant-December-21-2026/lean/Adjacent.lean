module

public import Height

@[expose] public section

set_option autoImplicit false
open Finset MeasureScout
noncomputable section
namespace FibFrame

/-- The consecutive-row recurrence works for every parity. -/
theorem row_next (a h t : ℕ) (u v : ℚ) :
    F (a+2*h+t+2) * row a h (t+2) (test u v) =
      (F (a+(a+2*h+t)+2) + e (a+h)*F (t+1)) * row a h (t+1) (test u v) -
        e (a+h) * F (a+t+1) * row a h t (test u v) := by
  have h₁ := row_first a h t (test u v)
  have h₂ := row_first a h (t+1) (test u v)
  have h₃ := row_second a h t u v
  have h₄ := fib_cross (t+1) (a+2*h+1) (a+1)
  rw [show t+1+(a+2*h+1)=a+2*h+t+2 by omega, show t+1+(a+1)=a+t+2 by omega,
      show a+2*h+t+2+(a+1)=a+(a+2*h+t)+3 by omega, e_succ] at h₄
  rw [show a+(a+2*h+(t+1))+2=a+(a+2*h+t)+3 by omega,
    show a+(t+1)+1=a+t+2 by omega] at h₂
  rw [show e (a+2*h+t+h) = e (a+h) * e t by
    rw [show a+2*h+t+h=a+h+t+2*h by omega,e_add,e_twice,mul_one,e_add]] at h₃
  apply mul_left_cancel₀ (Fpos (by omega : 0 < a+(a+2*h+t)+3)).ne'
  linear_combination
    F (a+1) * h₃ + F (a+(a+2*h+t)+3) * h₁ - F (a+2*h+t+2) * h₂ +
      e (a+h) * row a h (t+1) (test u v) * h₄

def Q (a h t : ℕ) := row a h t (test 1 0)
def P (a h t : ℕ) := row a h t (test 0 (-1))
def wr (a h t : ℕ) := Q a h t * P a h (t+1) - Q a h (t+1) * P a h t

theorem wr_step (a h t : ℕ) :
    F (a+1) * F (a+2*h+t+2) * wr (a+1) h t =
      -e t * F (a+t+1) * F (a+2*h+1) * wr a h t := by
  have hsign : e (a+h) * e (a+2*h+t+h) = e t := by
    rw [← e_add, show a+h+(a+2*h+t+h)=2*(a+2*h)+t by omega,e_add,e_twice,one_mul]
  unfold wr Q P
  have H (x y z w u v r s A B C D E G : ℚ)
      (hx : A*r = B*z - C*x) (hy : A*s = B*w - C*y)
      (hu : D*u = E*r + G*z) (hv : D*v = E*s + G*w) :
      A*D*(r*v-u*s) = -C*G*(x*w-z*y) := by
    linear_combination G*w*hx - G*z*hy - A*s*hu + A*r*hv
  have he := H _ _ _ _ _ _ _ _ _ _ _ _ _ _ (row_first a h t (test 1 0))
    (row_first a h t (test 0 (-1))) (row_second a h t 1 0) (row_second a h t 0 (-1))
  rw [he, ← hsign]
  ring

theorem Q_zero (h t : ℕ) : Q 0 h t = Q 0 h 0 := by
  have h1 (j : ℕ) : rise 0 j = 1 := by
    rw [rise, zero_add, fac_zero, one_mul, div_self (fac_ne _)]
  simp only [Q, row, weight, test, zero_mul, sub_zero, h1, mul_one]

theorem Q_base (h : ℕ) : Q 0 h 0 ≠ 0 := by
  induction h with
  | zero =>
    simp [Q,row,test,weight,rise]
  | succ h ih =>
    have hr := row_height 0 h 0 (dvd_zero 2) (test 1 0)
    change Q 0 (h+1) 0 = Q 0 h 2 + e h * luc (0+2*h+1) * Q 0 h 1 - Q 0 h 0 at hr
    rw [Q_zero h 2, Q_zero h 1, add_sub_cancel_left] at hr
    rw [hr, luc_succ]
    exact mul_ne_zero (mul_ne_zero (e_ne _) (add_pos_of_nonneg_of_pos
      (by unfold F; positivity) (Fpos (by omega))).ne') ih

theorem P_base (h t : ℕ) : P 0 h (t+1) - P 0 h t ≠ 0 := by
  have h1 (j : ℕ) : rise 0 j = 1 := by
    rw [rise, zero_add, fac_zero, one_mul, div_self (fac_ne _)]
  have hd : P 0 h (t+1) - P 0 h t = row 0 h t (fun i => 1/F (i+1)) := by
    unfold P row
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    simp only [weight, h1, mul_one, test, neg_mul, one_mul, sub_neg_eq_add, zero_add,
      show 2*h+(t+1)-k=2*h+t-k+1 by omega]
    unfold partialSum
    rw [sum_Ioc_succ_top (by omega : 0 ≤ 2*h+t-k)]
    ring
  rw [hd, row_moment _ _ _ _ (by decide), hom]
  apply mul_ne_zero (div_ne_zero (fac_ne _) (fac_ne _))
  apply div_ne_zero
  · simp
  · apply prod_ne_zero_iff.mpr
    intro i hi
    have := mem_range.mp hi
    exact det_ne (by omega)

theorem wr_ne (a h t : ℕ) : wr a h t ≠ 0 := by
  induction a with
  | zero =>
    rw [wr, Q_zero h t, Q_zero h (t+1), ← mul_sub]
    exact mul_ne_zero (Q_base _) (P_base _ _)
  | succ a ih =>
    intro hz
    have H := wr_step a h t
    rw [hz,mul_zero] at H
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (e_ne t))
      (Fpos (by omega)).ne') (Fpos (by omega)).ne') ih) H.symm

theorem test_linear (a h t : ℕ) (u v : ℚ) :
    row a h t (test u v) = u * Q a h t - v * P a h t := by
  simp only [Q,P,row,test,neg_mul,one_mul,zero_mul,sub_zero,sub_neg_eq_add,
    zero_add,mul_one,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl (by intros; ring)

theorem test_pair_nonzero (a h t : ℕ) (u v : ℚ) (hv : v ≠ 0) :
    row a h t (test u v) ≠ 0 ∨ row a h (t+1) (test u v) ≠ 0 := by
  rw [test_linear,test_linear]
  by_contra! hz
  apply mul_ne_zero hv (wr_ne a h t)
  unfold wr
  linear_combination Q a h (t+1) * hz.1 - Q a h t * hz.2

end FibFrame
