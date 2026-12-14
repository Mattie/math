module

public import FieldBlock
public import FieldDigits
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Digit estimates for the sharp third term in the fixed-field bound. -/

namespace Expo.Third

variable {p : ℕ}

/-- Sum of base-p digits. -/
def ds (p n : ℕ) := (Nat.digits p n).sum

theorem ds_add (hp : p.Prime) (i j : ℕ) :
    ds p (i+j) ≤ ds p i + ds p j := Weighted.digit_sum_add_le hp i j

theorem ds_le (p j : ℕ) : ds p j ≤ j := Nat.digit_sum_le p j

private theorem ds_one_digit {j : ℕ} (hj : j < p) :
    ds p j = j := by
  by_cases h : j = 0
  · simp [ds, h]
  simp [ds, Nat.digits_of_lt p j h hj]

theorem ds_block (hp : p.Prime) {r j : ℕ} (hj : j < p ^ r) (k : ℕ) :
    ds p (p^r*k+j) = ds p j + ds p k := FieldBlock.digit_sum_block hp rfl hj k

private theorem ds_cons (hp : p.Prime) {j : ℕ} (hj : j < p) (k : ℕ) :
    ds p (p*k+j) = j + ds p k := by
  simpa [ds_one_digit hj] using ds_block hp (r:=1) (j:=j) (by simpa using hj) k

/-- Complementing inside a full block flips each digit independently. -/
theorem complement (hp : p.Prime) {j b : ℕ} (hj : j < p^b) :
    ds p j + ds p (p^b-1-j) = (p-1)*b := by
  induction b generalizing j with
  | zero =>
    rw [pow_zero] at hj
    simp [ds, show j=0 by omega]
  | succ b ih =>
    have h : j / p < p^b := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]; exact hj
    have hs := Nat.mod_lt j hp.pos
    have he := Nat.div_add_mod j p
    have hd : ds p j = j%p + ds p (j/p) := by
      simpa only [he] using ds_cons hp hs (j/p)
    have hmul := Nat.mul_le_mul_left p (show j/p+1 ≤ p^b by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have hcomp : p^(b+1)-1-j = p*(p^b-1-j/p)+(p-1-j%p) := by
      rw [pow_succ', Nat.mul_sub, Nat.mul_sub, Nat.mul_one]; omega
    have hi := ih h
    rw [hd, hcomp, ds_cons hp (by omega : p-1-j%p < p), Nat.mul_succ]; omega

theorem complement_bound (hp : p.Prime) {d j g : ℕ}
    (hj : j < d) (hd : d ≤ p^g) :
    ds p j + ds p (d-j-1) ≤ (p-1)*g + ds p d := by
  have h := ds_add hp (p^g-1-j) d
  rw [show p^g-1-j+d=p^g*1+(d-j-1) by rw [mul_one]; omega,
      ds_block hp (by omega : d-j-1<p^g)] at h
  have := complement hp (by omega : j < p^g)
  omega

/-- Every position just before a block boundary has many high digits. -/
theorem borrow (hp : p.Prime) {x r i : ℕ} (hx : p^r ≤ x) (hi : i < p^r) :
    ds p x + (p-1)*r ≤ ds p (x - x % (p^r) - i - 1) + x % (p^r) + 1 + i := by
  let k := x / p^r
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le (pow_pos hp.pos r)).mpr (by simpa)
  have hs := Nat.mod_lt x (pow_pos hp.pos r)
  have he : p^r*k+x%p^r=x := Nat.div_add_mod _ _
  have hd := ds_block hp hs k
  rw [he] at hd
  have hmul := Nat.mul_le_mul_left (p^r) hk
  rw [mul_one] at hmul
  have hpr := pow_pos hp.pos r
  have hsub : x-x%p^r-i-1=p^r*(k-1)+(p^r-1-i) := by
    rw [Nat.mul_sub, Nat.mul_one]; omega
  rw [hsub, ds_block hp (by omega : p^r-1-i < p^r)]
  have hl := ds_add hp (k-1) 1
  rw [Nat.sub_add_cancel hk] at hl
  have := complement hp hi
  have := ds_le p 1
  have := ds_le p (x%p^r)
  have := ds_le p i
  omega

end Expo.Third
