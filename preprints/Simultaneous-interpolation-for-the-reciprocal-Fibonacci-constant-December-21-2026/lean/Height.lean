module

public import Steps

@[expose] public section

set_option autoImplicit false
open Finset MeasureScout
noncomputable section
namespace FibFrame

def luc (j : ℕ) : ℚ := 2 * F (j+1) - F j

theorem luc_succ (c : ℕ) : luc (c+1) = F c + F (c+2) := by
  unfold luc
  rw [Fsucc]
  ring

theorem fib_add (x y : ℕ) :
    F (x+y+1) = F x * F y + F (x+1) * F (y+1) := by
  induction y using Nat.twoStepInduction with
  | zero => simp [F]
  | one => rw [Fsucc]; norm_num [show F 1 = 1 by simp [F], show F 2 = 1 by decide]
  | more y h₀ h₁ =>
    rw [show x+(y+2)+1=x+y+1+2 by omega, Fsucc (x+y+1), h₀,
        show x+y+1+1=x+(y+1)+1 by omega,h₁, show y+2+1=y+1+2 by omega,
        Fsucc (y+1), Fsucc y]
    ring

theorem fib_height (x y : ℕ) (hc : e (x+y) = 1) :
    F (x+y+1) * F (x+y+2) + e x * (F y * F (y+1) + F x * F (x+1)) =
      luc (x+y+1) * F (x+1) * F (y+1) := by
  have hxy : e y = e x := by
    have hh := e_sub (show x ≤ x+y by omega)
    simpa only [Nat.add_sub_cancel_left, hc, one_mul] using hh
  have h₁ := det_add x y
  have h₂ := det_add y (x+1)
  change _ = e x * F y at h₁
  change _ = e y * F (x+1) at h₂
  rw [hxy, show y+(x+1) = x+y+1 by omega] at h₂
  unfold det at h₁ h₂
  rw [luc_succ]
  linear_combination F (x+y+2) * fib_add x y - F (y+1) * h₁ - F x * h₂

def prev (h c : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => band h c k

theorem band_next (h x y : ℕ) :
    F (x+1) * band h (x+y) (x+1) =
      -e x * e h * F y * band h (x+y) x := by
  have h₁ := band_keep h (x+y) (x+1)
  rw [show x+y+1-(x+1)=y by omega] at h₁
  have h₂ := band_drop h (x+y) x
  rw [e_succ] at h₂
  apply mul_left_cancel₀ (Fpos (Nat.succ_pos (x+y))).ne'
  rw [mul_left_comm, h₁, mul_left_comm (F (x+y+1)), h₂]
  ring_nf
  simp only [sq, e_mul, mul_one]

theorem band_prev (h x y : ℕ) :
    F (y+1) * prev h (x+y) x = e x * e h * F x * band h (x+y) x := by
  cases x with
  | zero => simp [prev, F]
  | succ x =>
    rw [show x.succ+y=x+(y+1) by omega, prev]
    have h₁ := band_next h x (y+1)
    rw [e_succ]
    rw [mul_assoc (-e x * e h), h₁]
    ring_nf
    simp only [sq, e_mul, mul_one]

theorem band_two (h x y : ℕ) :
    F (x+1) * F (y+1) * band (h+1) (x+y+2) (x+1) =
      e h * F (x+y+1) * F (x+y+2) * band h (x+y) x := by
  have h₁ := band_keep h (x+y+1) (x+1)
  rw [show x+y+1+1-(x+1) = y+1 by omega] at h₁
  have h₂ := band_drop h (x+y) x
  have he : band (h+1) (x+y+2) (x+1) = e (x+1) * band h (x+y+2) (x+1) := by
    unfold band
    rw [ite_eq_left (by omega : x+1 ≤ x+y+2), ite_eq_left (by omega : x+1 ≤ x+y+2), sign_height]
    ring
  rw [he]
  calc
    _ = e (x+1) * F (x+1) * (F (y+1) * band h (x+y+2) (x+1)) := by ring
    _ = _ := by
      rw [← h₁, mul_right_comm (e h * F (x+y+1)), mul_assoc (e h) (F (x+y+1)), h₂]
      ring_nf
      simp only [sq, e_mul, mul_one]

theorem band_height (h c k : ℕ) (hc : e c = 1) (hk : k ≤ c+1) :
    band (h+1) (c+2) (k+1) = band h c (k+1) +
      (e h * luc (c+1) * band h c k - prev h c k) := by
  by_cases he : k = c+1
  · subst k
    rw [prev, band_over h (by omega : c < c+1+1), band_over h (by omega : c < c+1)]
    have edge (u d : ℕ) : band u d d = sign u d := by
      rw [band, ite_eq_left (le_refl d), Nat.sub_self, fac_zero, mul_one, mul_div_cancel_right₀ _ (fac_ne _)]
    rw [edge, edge, sign_height, sign_succ, sign_succ, e_succ, e_succ, hc]
    ring_nf
    simp [sq]
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show k ≤ c by omega)
  subst c
  apply mul_left_cancel₀ (mul_ne_zero (Fpos (Nat.succ_pos k)).ne' (Fpos (Nat.succ_pos y)).ne')
  rw [band_two]
  linear_combination e h * band h (k+y) k * fib_height k y hc -
    F (y+1) * band_next h k y + F (k+1) * band_prev h k y


def conv (h c L : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ k ∈ range (c+1), band h c k * f (L-k)

theorem conv_height (h c L : ℕ) (hc : e c = 1) (f : ℕ → ℚ) :
    conv (h+1) (c+2) (L+2) f =
      conv h c (L+2) f + e h * luc (c+1) * conv h c (L+1) f - conv h c L f := by
  have H := sum_split (c+1)
    (fun k => band (h+1) (c+2) k * f (L+2-k))
    (fun k => band h c k * f (L+2-k))
    (fun k => (e h * luc (c+1) * band h c k - prev h c k) * f (L+1-k))
    (by simp) (by
      intro k hk
      rw [band_height h c k hc hk, Nat.succ_sub_succ_eq_sub, add_mul])
  have h₁ : ∑ k ∈ range (c+1+2), band h c k * f (L+2-k) = conv h c (L+2) f := by
    rw [sum_range_succ, sum_range_succ, band_over h (by omega : c < c+1+1),
      band_over h (by omega : c < c+1)]
    simp [conv]
  have h₂ : ∑ k ∈ range (c+1+1), prev h c k * f (L+1-k) = conv h c L f := by
    rw [sum_range_succ']
    simp [prev, conv]
  have h₃ : ∑ k ∈ range (c+1+1), band h c k * f (L+1-k) = conv h c (L+1) f := by
    rw [sum_range_succ, band_over h (by omega : c < c+1)]
    simp [conv]
  simp only [sub_mul, mul_assoc (e h * luc _), sum_sub_distrib, ← mul_sum] at H
  rw [h₁,h₂,h₃,← add_sub_assoc] at H
  exact H

theorem row_height (a h t : ℕ) (ha : 2 ∣ a) (f : ℕ → ℚ) :
    row a (h+1) t f =
      row a h (t+2) f + e h * luc (a+2*h+1) * row a h (t+1) f - row a h t f := by
  have hc : e (a+2*h) = 1 := by
    obtain ⟨j, rfl⟩ := ha
    rw [e_add, e_twice, e_twice, one_mul]
  have he (i j : ℕ) : row a i j f = conv i (a+2*i) (a+2*i+j) (fun k => rise a k * f k) := by
    simp only [row, weight, conv, mul_assoc]
  simp only [he, show a+2*(h+1)=a+2*h+2 by omega, show a+2*h+2+t=a+2*h+t+2 by omega,
    show a+2*h+(t+2)=a+2*h+t+2 by omega, show a+2*h+(t+1)=a+2*h+t+1 by omega]
  exact conv_height _ _ _ hc _

end FibFrame
