module

public import Strip
public import SharpDigits

@[expose] public section

/-! All row differences in a column have compatible balanced signs. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Erdos406Runs.Witness Paired Paired.Balanced

variable {J n k i j s t r : ℕ} {h b q : ℤ}

/-- The part of row j left after subtracting its common background. -/
def delta (k : ℕ) (b q : ℤ) (j : ℕ) : ℤ := 3^(j+k)*b + 3^(2*j)*q

def Compatible (k r : ℕ) (b q : ℤ) : Prop :=
  ∀ i < 2*k+2*r+2, ∀ j ≤ k+2*r+2, ∀ j' ≤ k+2*r+2,
    sdigit (delta k b q j) i = 1 → 0 ≤ sdigit (delta k b q j') i

lemma compatible_rows (a : Rows J n h (3^k*b) q)
    (hj : k+2*r+2 ≤ J) (hn : 2*k+2*r+2 ≤ n) : Compatible k r b q := by
  have clean := background a (l:=2*k+2*r+2) (by omega) hn (by omega)
  intro i hi
  have value (j : ℕ) (hj' : j ≤ k+2*r+2) :
      0 ≤ sdigit (delta k b q j) i + bit h i ∧
      sdigit (delta k b q j) i + bit h i ≤ 1 := by
    have row : CleanTo (2*k+2*r+2) (h + delta k b q j) := by
      rw [delta,←add_assoc,pow_add,mul_assoc]
      exact shorten (a j (by omega)) hn
    have e := sdigit_sub ((tidy_clean ..).mpr clean) ((tidy_clean ..).mpr row) hi
    rw [add_sub_cancel_left] at e
    rw [e,sub_add_cancel]
    exact ⟨Int.emod_nonneg _ (by decide),row.bit_le i hi⟩
  intro j hj' j' hj'' eq
  have := (value j hj').2
  have := (value j' hj'').1
  omega

lemma Compatible.flip (a : Compatible k r b q) : Compatible k r (-b) (-q) := by
  intro i hi j hj j' hj'
  have e (d : ℕ) : delta k (-b) (-q) d = -(delta k b q d) := by
    unfold delta
    ring
  rw [e,e j',digit_neg,digit_neg]
  intro h
  by_contra h'
  have := bounds (delta k b q j') i
  have := a i hi j' hj' j hj (by omega)
  omega

lemma forward_formula (k s : ℕ) (b q : ℤ) :
    delta k b q (k+s) = 3^(2*k+s)*(b+3^s*q) := by
  rw [delta,show k+s+k=2*k+s by omega,show 2*(k+s)=2*k+s+s by omega,
    pow_add (3:ℤ) (2*k+s) s]
  ring

lemma back_formula (k t : ℕ) (ht : t ≤ k) (b q : ℤ) :
    delta k b q (k-t) = 3^(2*(k-t))*(q+3^t*b) := by
  rw [delta,show k-t+k=2*(k-t)+t by omega,pow_add (3:ℤ) (2*(k-t)) t]
  ring

lemma read_shift {m d : ℕ} (hd : i = m+d) (x : ℤ) :
    sdigit (3^m*x) i = sdigit x d := by
  rw [sdigit_shift,ite_eq_left (by omega : m ≤ i),show i-m=d by omega]

/-- Row k+s, s positive, fixes the orientation of column 2k+s. -/
lemma Compatible.forced (a : Compatible k r b q) (hb : sdigit b 0 = 1)
    (hi : 2*k < i) (hi' : i < 2*k+2*r+2) (hj : j ≤ k+2*r+2) :
    0 ≤ sdigit (delta k b q j) i := by
  let s := i - 2*k
  have hs : 0 < s := by dsimp [s]; omega
  apply a i hi' (k+s) (by dsimp [s]; omega) j hj
  rw [forward_formula, read_shift (d:=0) (by dsimp [s]; omega), digit_below _ _ hs,hb]

lemma Compatible.forward (a : Compatible k r b q) (hb : sdigit b 0 = 1)
    (hs : 0 < s) (hi : s+i < 2*r+2) : 0 ≤ sdigit (b+3^s*q) i := by
  have z := a.forced hb (i:=2*k+s+i) (j:=k+s) (by omega) (by omega) (by omega)
  rwa [forward_formula,read_shift (d:=i) rfl] at z

lemma Compatible.back (a : Compatible k r b q) (hb : sdigit b 0 = 1)
    (ht : t ≤ k) (hi : 2*t < i) (hi' : i ≤ t+r) :
    0 ≤ sdigit (q+3^t*b) i := by
  have z := a.forced hb (i:=2*(k-t)+i) (j:=k-t) (by omega) (by omega) (by omega)
  rwa [back_formula _ _ ht,read_shift (d:=i) rfl] at z

lemma Compatible.linear (a : Compatible k r b q) (hb : sdigit b 0 = 1)
    (hi : 0 < i) (hi' : i ≤ r) :
    0 ≤ sdigit b i ∧ 0 ≤ low (sdigit b i + sdigit q 0) := by
  have f := a.forward hb (s:=i+1) (i:=i) (by omega) (by omega)
  have g := a.forward hb (s:=i) (i:=i) hi (by omega)
  rw [digit_below _ _ (by omega : i < i+1)] at f
  rw [digit_start] at g
  exact ⟨f,g⟩

/-- In column 2k-e, the row k-e/2 exposes the unshifted digit of q. -/
lemma Compatible.even_gap (a : Compatible k r b q) (hb : sdigit b 0 = 1)
    (hq : sdigit q 0 = 1) {e : ℕ} (he : 0 < e) (hek : e ≤ k) (hp : e % 2 = 0) :
    sdigit q e ≠ 1 := by
  have z := a (2*k-e) (by omega) (k-e/2) (by omega) (k-e) (by omega)
  rw [back_formula k (e/2) (by omega),back_formula k e hek,
    read_shift (d:=0) (by omega),read_shift (d:=e) (by omega),
    digit_below _ _ (by omega : 0 < e/2),hq,digit_start,hb] at z
  intro h
  rw [h] at z
  exact absurd (z rfl) (by decide)

end Erdos406Runs.Intervals.Long
