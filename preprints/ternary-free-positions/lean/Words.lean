module

public import Digits

@[expose] public section

set_option autoImplicit false
namespace Erdos406Runs.Witness
open Finset

variable {w z Q x y : ℤ} {H n m p i j : ℕ}

lemma pos3i (n : ℕ) : 0 < (3:ℤ)^n := by positivity

lemma congrDivMod {m d : ℤ} (hd : d ≠ 0) (he : w ≡ z [ZMOD d*m]) :
    w / d % m = z / d % m := by
  obtain ⟨t,ht⟩ := he.dvd
  rw [show z = w + d * (m*t) by rw [← mul_assoc, ← ht]; ring,
      Int.add_mul_ediv_left _ _ hd, Int.add_mul_emod_self_left]

lemma block_eq (hq : 0 < Q) (h : w ≡ z [ZMOD Q^(p+1)]) :
    block Q w p = block Q z p :=
  congrDivMod (pow_pos hq p).ne' (by rwa [← pow_succ])

lemma bit_eq (h : w ≡ z [ZMOD (3:ℤ)^n]) (hi : i < n) : bit w i = bit z i :=
  block_eq (Q := 3) (by decide) (h.of_dvd (pow_dvd_pow _ hi))

lemma block_nonneg (hq : 0 < Q) (w : ℤ) (i : ℕ) : 0 ≤ block Q w i :=
  Int.emod_nonneg _ hq.ne'

lemma block_lt (hq : 0 < Q) (w : ℤ) (i : ℕ) : block Q w i < Q :=
  Int.emod_lt_of_pos _ hq

lemma low_bit (w z : ℤ) (hi : i < n) : bit (w+3^n*z) i = bit w i :=
  bit_eq (Int.add_mul_emod_self_left ..) hi

lemma high_bit (hw : 0 ≤ w) (lt : w < 3^n) (z : ℤ) (i : ℕ) :
    bit (w+3^n*z) (n+i) = bit z i := by
  rw [bit, pow_add, ← Int.ediv_ediv_of_nonneg (pos3i _).le, Int.add_mul_ediv_left _ _ (pos3i _).ne',
      Int.ediv_eq_zero_of_lt hw lt, zero_add, bit]

lemma bit_block (hq : Q = 3^H) (w : ℤ) (p : ℕ) (hi : i < H) :
    bit (block Q w p) i = bit w (H*p+i) := by
  subst Q
  rw [block, ← pow_mul, bit_eq (z := w / 3^(H*p)) (n := H) (by
    show _ % _ % _ = _
    exact Int.emod_emod ..) hi, bit, Int.ediv_ediv_of_nonneg (pos3i _).le, ← pow_add, bit]

lemma low_block (hq : 0 < Q) (w z : ℤ) (hi : i < n) :
    block Q (w+Q^n*z) i = block Q w i :=
  block_eq hq (Int.ModEq.of_dvd (pow_dvd_pow _ hi) (Int.add_mul_emod_self_left ..))

lemma high_block (hq : 0 < Q) (hw : 0 ≤ w) (lt : w < Q^n) (z : ℤ) (i : ℕ) :
    block Q (w+Q^n*z) (n+i) = block Q z i := by
  rw [block, pow_add, ← Int.ediv_ediv_of_nonneg (pow_pos hq _).le, Int.add_mul_ediv_left _ _ (pow_pos hq _).ne',
      Int.ediv_eq_zero_of_lt hw lt, zero_add, block]

lemma Word.join (hw : Word n w) (hz : Word m z) : Word (n+m) (w+3^n*z) := by
  refine ⟨add_nonneg hw.nonneg (mul_nonneg (pos3i _).le hz.nonneg),?_,?_⟩
  · have hl := mul_le_mul_of_nonneg_left (show z+1 ≤ 3^m by have := hz.lt; omega) (pos3i n).le
    rw [pow_add]
    linarith only [hl, hw.lt]
  intro i hi
  by_cases h : i < n
  · rw [low_bit _ _ h]
    exact hw.clean _ h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [high_bit hw.nonneg hw.lt]
  exact hz.clean _ (by omega)

lemma Word.zero (n : ℕ) : Word n 0 := ⟨le_rfl, pos3i _, by simp [bit]⟩

lemma Word.pad (hw : Word n w) (h : n ≤ m) : Word m w := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [mul_zero, add_zero] using hw.join (Word.zero d)

lemma Word.shift (hw : Word n w) (i : ℕ) : Word (i+n) (3^i*w) := by
  simpa only [zero_add] using (Word.zero i).join hw

lemma Word.trim (hw : Word n w) (hm : m ≤ n) (hlt : w < 3^m) : Word m w :=
  ⟨hw.nonneg, hlt, fun j hj => hw.clean j (lt_of_lt_of_le hj hm)⟩

lemma Word.residue (hw : Word n w) (hm : m ≤ n) : Word m (w % 3^m) := by
  refine ⟨Int.emod_nonneg _ (pos3i _).ne', Int.emod_lt_of_pos _ (pos3i _), ?_⟩
  intro i hi
  rw [bit_eq (z := w) (n := m) (Int.emod_emod ..) hi]
  exact hw.clean _ (by omega)

lemma Word.block (hw : Word n w) (hq : Q = 3^H) (h : H*p+H ≤ n) :
    Word H (Witness.block Q w p) := by
  have q : 0 < Q := hq.symm ▸ pos3i _
  refine ⟨block_nonneg q _ _, (block_lt q _ _).trans_le hq.le, ?_⟩
  intro i hi
  rw [bit_block hq _ _ hi]
  exact hw.clean _ (by omega)

open Erdos406Runs.GrowWord
lemma smallWord (n : ℕ) (x : ℤ) (h : 0 ≤ x ∧ x < 3^n ∧ good n x.toNat = true) :
    Word n x := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i hi
  have he := Int.ofNat_le.mpr (checkClean h.2.2 i hi)
  rw [Int.natCast_emod,Int.natCast_ediv,Int.toNat_of_nonneg h.1,Nat.cast_pow] at he
  exact he

lemma Word.one (hn : 0 < n) : Word n 1 :=
  (smallWord 1 1 (by decide)).pad hn

lemma Word.half (hw : Word n w) : 2*w < 3^n := by
  have clean : Erdos406Runs.FirstZeroLow.Clean n w.toNat := by
    intro i hi
    apply Int.ofNat_le.mp
    rw [Int.natCast_emod,Int.natCast_ediv,Int.toNat_of_nonneg hw.nonneg,Nat.cast_pow]
    exact hw.clean _ hi
  have h := Int.ofNat_lt.mpr (clean.half n le_rfl)
  rw [Nat.cast_mul,Int.natCast_emod,Int.toNat_of_nonneg hw.nonneg,Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
     Int.emod_eq_of_lt hw.nonneg hw.lt] at h
  exact h

lemma Word.tail (hw : Word (n+1) w) : Word n (w/3) := by
  refine ⟨Int.ediv_nonneg hw.nonneg (by decide), ?_, ?_⟩
  · rw [Int.ediv_lt_iff_lt_mul (by decide : (0:ℤ)<3), ← pow_succ]
    exact hw.lt
  intro i hi
  have h := hw.clean (i+1) (by omega)
  rwa [bit, pow_succ', ← Int.ediv_ediv_of_nonneg (by decide : (0:ℤ)≤3)] at h

lemma single (h : 0 ≤ w) (h' : w ≤ 1) : Word 1 w := by
  rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl
  · exact Word.zero _
  · exact Word.one (by decide)

lemma Word.complement (hw : Word n w) (e : 2*x + 1 = 3^n) :
    Word n (x-w) := by
  induction n generalizing x w with
  | zero =>
    rw [pow_zero] at e
    have l := hw.lt
    rw [pow_zero] at l
    have := hw.nonneg
    rw [show x-w = 0 by omega]
    exact Word.zero 0
  | succ n ih =>
    have rem := hw.clean 0 (by omega)
    simp [bit] at rem
    have hr := single (w := 1-w%3) (by omega) (by omega)
    rw [pow_succ] at e
    have hs := hr.join (ih hw.tail (x := x/3) (by omega))
    rw [add_comm 1 n, pow_one, show 1-w%3 + 3*(x/3-w/3) = x-w by omega] at hs
    exact hs

lemma ones_eq (n : ℕ) : 2 * (((3:ℤ)^n-1)/2) + 1 = 3^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

lemma ones_word (e : 2*x + 1 = 3^n) : Word n x := by
  simpa only [sub_zero] using (Word.zero _).complement e

lemma splitWord (hw : 0 ≤ w) (lt : w < 3^n) :
    ∃ x y : ℤ, Word n x ∧ Word n y ∧ x+y=w := by
  induction n generalizing w with
  | zero => exact ⟨0,0,Word.zero _,Word.zero _,by rw [pow_zero] at lt; omega⟩
  | succ n ih =>
    rw [pow_succ] at lt
    obtain ⟨x,y,hx,hy,he⟩ := ih (show 0 ≤ w/3 by omega) (by omega)
    have h0 := single (w := min (w%3) 1) (by omega) (by omega)
    have h1 := single (w := w%3-min (w%3) 1) (by omega) (by omega)
    rw [add_comm n 1]
    exact ⟨_,_,h0.join hx,h1.join hy,by rw [pow_one]; omega⟩

end Erdos406Runs.Witness
