module

public import Moments

@[expose] public section

/- Elementary updates for the raw frame. -/
set_option autoImplicit false
open Finset MeasureScout
noncomputable section
namespace FibFrame

theorem e_sub {k c : ℕ} (hk : k ≤ c) : e (c-k) = e c * e k := by
  calc
    _ = e (c-k) * e k * e k := by rw [mul_assoc,e_mul,mul_one]
    _ = _ := by rw [← e_add, Nat.sub_add_cancel hk]

theorem band_move (h c d k : ℕ) (hk : k ≤ c) :
    F (c-k+d) * band h (c+1) (k+1) =
      F (c+1+d) * band h c (k+1) - e c * e h * F d * band h c k := by
  have hf := fib_cross (c-k) d (k+1)
  rw [show c-k+(k+1) = c+1 by omega, show c-k+d+(k+1)=c+1+d by omega, e_sub hk] at hf
  have h₁ := band_keep h c (k+1)
  rw [Nat.succ_sub_succ_eq_sub] at h₁
  have h₂ := band_drop h c k
  rw [e_succ] at h₂
  apply mul_left_cancel₀ (Fpos (Nat.succ_pos c)).ne'
  rw [mul_sub, mul_left_comm _ (F (c+1+d)), h₁, mul_left_comm (F (c+1)) (_ * _ * _), h₂]
  linear_combination band h (c+1) (k+1) * hf +
    e c * e k * F d * F (k+1) * band h (c+1) (k+1) * (-1) * e_mul h

theorem rise_move (a j k : ℕ) :
    F (j+1+k) * rise (a+1) (j+1) =
      F (a+j+2+k) * rise (a+1) j + e (j+1) * F k * rise a (j+1) := by
  have hf := fib_cross (j+1) (a+1) k
  rw [show j+1+(a+1) = a+j+2 by omega] at hf
  apply mul_left_cancel₀ (Fpos (Nat.succ_pos j)).ne'
  rw [mul_left_comm, rise_right, show a+1+j+1 = a+j+2 by omega, mul_add,
    mul_left_comm (F (j+1)) (F (a+j+2+k)), mul_left_comm (F (j+1)) (e _ * _), rise_swap]
  linear_combination rise (a+1) j * hf

theorem sum_split (c : ℕ) (z x y : ℕ → ℚ)
    (h₀ : z 0 = x 0) (hs : ∀ k ≤ c, z (k+1) = x (k+1) + y k) :
    ∑ k ∈ range (c+2), z k = ∑ k ∈ range (c+2), x k + ∑ k ∈ range (c+1), y k := by
  rw [sum_range_succ' z, sum_range_succ' x, h₀,
      sum_congr rfl (fun k hk => hs k (Nat.le_of_lt_succ (mem_range.mp hk))), sum_add_distrib]
  ring

theorem row_first (a h t : ℕ) (f : ℕ → ℚ) :
    F (a+1) * row (a+1) h t f =
      F (a+(a+2*h+t)+2) * row a h (t+1) f - e (a+h) * F (a+t+1) * row a h t f := by
  let c := a+2*h
  have hc : a+1+2*h = c+1 := by unfold c; omega
  have he : e (a+h) = e c * e h := by simp only [c, e_add, e_twice, mul_one]
  have H (k : ℕ) (hk : k ≤ c) :
      F (a+1) * (weight (a+1) h t (k+1) * f (c+1+t-(k+1))) =
        F (a+(c+t)+2) * (weight a h (t+1) (k+1) * f (c+(t+1)-(k+1))) +
        -(e (a+h) * F (a+t+1)) * (weight a h t k * f (c+t-k)) := by
    unfold weight
    rw [hc]
    change F (a+1) * (band h (c+1) (k+1) * rise (a+1) _ * _) =
      F _ * (band h c (k+1) * rise a (c+(t+1)-(k+1)) * _) +
      _ * (band h c k * rise a (c+t-k) * _)
    rw [show c+1+t-(k+1) = c+t-k by omega, show c+(t+1)-(k+1) = c+t-k by omega,
      ← mul_assoc (F (a+1)), mul_left_comm (F (a+1)), rise_left, he]
    have hb := band_move h c (a+t+1) k hk
    rw [show c-k+(a+t+1) = a+(c+t-k)+1 by omega, show c+1+(a+t+1)=a+(c+t)+2 by omega] at hb
    linear_combination rise a (c+t-k) * f (c+t-k) * hb
  have H₀ : F (a+1) * (weight (a+1) h t 0 * f (c+1+t-0)) =
      F (a+(c+t)+2) * (weight a h (t+1) 0 * f (c+(t+1)-0)) := by
    simp only [weight, hc, band_zero, Nat.sub_zero, one_mul, ← mul_assoc, rise_left]
    unfold c
    rw [show a+2*h+1+t = a+2*h+(t+1) by omega, show a+(a+2*h+(t+1))+1=a+(a+2*h+t)+2 by omega]
  have hx : weight a h (t+1) (c+1) = 0 := by
    rw [weight, band_over h (show a+2*h < c+1 by unfold c; omega), zero_mul]
  rw [row, row, row, hc, sub_eq_add_neg, ← neg_mul, mul_sum, mul_sum, mul_sum]
  have Hs := sum_split c
    (fun k => F (a+1) * (weight (a+1) h t k * f (c+1+t-k)))
    (fun k => F (a+(c+t)+2) * (weight a h (t+1) k * f (c+(t+1)-k)))
    (fun k => -(e (a+h) * F (a+t+1)) * (weight a h t k * f (c+t-k))) H₀ H
  rw [sum_range_succ (fun k => F (a+(c+t)+2) * (weight a h (t+1) k * f (c+(t+1)-k))),
      hx, zero_mul, mul_zero, add_zero] at Hs
  exact Hs

theorem row_second_aux (a h t : ℕ) (f : ℕ → ℚ) :
    F (a+2*h+t+2) * row (a+1) h (t+1) f =
      F (a+(a+2*h+t)+3) * row (a+1) h t (fun i => f (i+1)) +
        e (a+2*h+t+h) * F (a+2*h+1) * row a h (t+1) f := by
  let c := a+2*h
  have hc : a+1+2*h = c+1 := by unfold c; omega
  rw [row, row, row, hc, mul_sum, mul_sum, mul_sum]
  apply sum_split c
  · simp only [weight, hc, band_zero, Nat.sub_zero, one_mul, ← mul_assoc, ← Nat.add_assoc]
    rw [show a+2*h+t+2 = c+1+t+1 by unfold c; omega, rise_right,
      show a+1+(c+1+t)+1 = a+a+2*h+t+3 by unfold c; omega]
  intro k hk
  let j := c+t-k
  have hj : c+1+t-(k+1) = j := by unfold j; omega
  have hl : c+1+(t+1)-(k+1) = j+1 := by unfold j; omega
  have hm : a+2*h+(t+1)-k = j+1 := by unfold j c; omega
  have ha := rise_move a j (k+1)
  rw [show j+1+(k+1)=a+2*h+t+2 by unfold j c; omega,
      show a+j+2+(k+1)=a+(a+2*h+t)+3 by unfold j c; omega] at ha
  have he : e (a+2*h+t+h) * (e (k+1) * e h) = e (j+1) := by
    rw [e_add (a+2*h+t), e_succ, show j+1 = a+2*h+t-k+1 by rfl,
      e_succ, e_sub (by unfold c at *; omega : k ≤ a+2*h+t)]
    linear_combination -e (a+2*h+t) * e k * e_mul h
  simp only [weight, hc, hl, hj, hm]
  rw [mul_assoc (e _), ← mul_assoc (F (a+2*h+1)), ← mul_assoc (F (a+2*h+1)), band_drop]
  rw [← mul_assoc (e _) , ← mul_assoc (e _), ← mul_assoc (e _), ← mul_assoc (e (a+2*h+t+h)) (e (k+1)*e h), he]
  linear_combination band h (c+1) (k+1) * f (j+1) * ha

theorem row_second (a h t : ℕ) (u v : ℚ) :
    F (a+2*h+t+2) * row (a+1) h (t+1) (test u v) =
      F (a+(a+2*h+t)+3) * row (a+1) h t (test u v) +
        e (a+2*h+t+h) * F (a+2*h+1) * row a h (t+1) (test u v) := by
  rw [row_second_aux, row_shift _ _ _ _ _ (by omega)]

end FibFrame
