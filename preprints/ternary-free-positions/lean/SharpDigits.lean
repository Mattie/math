module

public import SignRule

@[expose] public section

/-! Carry and comparison lemmas for the sharp bound. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Paired.Balanced

variable {l n k i j t r : ℕ} {x y b q : ℤ}

lemma bounds (x : ℤ) (i : ℕ) : -1 ≤ sdigit x i ∧ sdigit x i ≤ 1 :=
  low_bounds _

lemma digit_neg (x : ℤ) (i : ℕ) : sdigit (-x) i = -sdigit x i := by
  induction i generalizing x with
  | zero => simp only [sdigit,tail,low]; omega
  | succ i ih =>
    have a : next (-x) = - next x := by unfold next; omega
    rw [sdigit,tail,a]
    exact ih (next x)

lemma digit_add {x y : ℤ} {i : ℕ}
    (h : ∀ u < i, -1 ≤ sdigit x u + sdigit y u ∧ sdigit x u + sdigit y u ≤ 1) :
    sdigit (x+y) i = low (sdigit x i + sdigit y i) := by
  induction i generalizing x y with
  | zero =>
    simp only [sdigit,tail]
    exact (low_add (low x + low y) (next x + next y)) ▸
      (show low (x+y) = low (low x + low y + 3*(next x + next y)) by
        congr 1
        linarith only [split_low x,split_low y])
  | succ i ih =>
    have h0 : -1 ≤ low x + low y ∧ low x + low y ≤ 1 := h 0 (by omega)
    have he : next (x+y) = next x + next y := by
      calc
        _ = next (low x + low y + 3*(next x + next y)) := by
          congr 1
          linarith only [split_low x,split_low y]
        _ = _ := by rw [next_add,next_of_signed h0,zero_add]
    rw [sdigit,tail,he]
    exact ih (x:=next x) (y:=next y) (fun u hu => h (u+1) (by omega))

lemma digit_start (x y : ℤ) (i : ℕ) :
    sdigit (x + 3^i*y) i = low (sdigit x i + sdigit y 0) := by
  rw [digit_add, sdigit_shift,ite_eq_left le_rfl,Nat.sub_self]
  intro u hu
  rw [sdigit_shift, ite_eq_right (by omega : ¬ i ≤ u),add_zero]
  exact bounds x u

lemma digit_below (x y : ℤ) {i j : ℕ} (h : i < j) :
    sdigit (x + 3^j*y) i = sdigit x i :=
  (sdigit_equiv (x:=x) (y:=x+3^j*y) (n:=j) (Int.modEq_of_dvd
    (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)) h).symm

lemma zero_tail (b : ℤ) (hb : sdigit b 0 = 1)
    (hz : ∀ i, 0 < i → i ≤ r → sdigit b i = 0) :
    b ≡ 1 [ZMOD (3:ℤ)^(r+1)] := by
  have same : pack (r+1) (sdigit b) = pack (r+1) (sdigit 1) := by
    apply pack_congr
    rintro (_|i) hi
    · exact hb
    rw [hz _ (by omega) (by omega)]
    change 0 = sdigit (next 1) i
    rw [show next 1 = 0 by decide]
    induction i with
    | zero => rfl
    | succ i ih =>
      change 0 = sdigit (next 0) i
      rw [show next 0 = 0 by decide]
      exact ih (by omega)
  exact (pack_sdigit_modEq b _).symm.trans (same ▸ pack_sdigit_modEq 1 _)

/-- Adding one cannot affect a position past a digit which is not +1. -/
lemma gap_one {e i : ℕ} {q : ℤ} (he : e < i) (hg : sdigit q e ≠ 1) :
    sdigit (q+1) i = sdigit q i := by
  induction i generalizing q e with
  | zero => omega
  | succ i ih =>
    change sdigit (next (q+1)) i = sdigit (next q) i
    by_cases h : low q = 1
    · have ht : next (q+1) = next q+1 := by unfold next low at *; omega
      rw [ht]
      cases e with
      | zero => exact False.elim (hg h)
      | succ e => exact ih (e:=e) (by omega) hg
    · have ht : next (q+1) = next q := by unfold next low at *; omega
      rw [ht]

lemma gap_power {e i t : ℕ} {q : ℤ} (ht : t ≤ e) (he : e < i)
    (hg : sdigit q e ≠ 1) : sdigit (q+3^t) i = sdigit q i := by
  induction t generalizing q e i with
  | zero => rw [pow_zero]; exact gap_one he hg
  | succ t ih =>
    obtain _|e := e
    · omega
    obtain _|i := i
    · omega
    change sdigit (next (q+3^(t+1))) i = sdigit (next q) i
    rw [pow_succ',next_add]
    exact ih (q:=next q) (e:=e) (by omega) (by omega) hg

lemma gap_digit {e i t : ℕ} {q : ℤ} (ht : t ≤ e) (he : e < i)
    (hg : sdigit q e ≠ 1) (hr : i ≤ t+r)
    (hb : b ≡ 1 [ZMOD (3:ℤ)^(r+1)]) :
    sdigit (q+3^t*b) i = sdigit q i := by
  have h : 3^t*b ≡ 3^t*1 [ZMOD (3:ℤ)^(t+(r+1))] := by
    rw [pow_add]
    exact hb.mul_left'
  rw [sdigit_equiv (h.add_left q) (by omega : i < t+(r+1)),mul_one]
  exact gap_power ht he hg

end Erdos406Runs.Intervals.Long
