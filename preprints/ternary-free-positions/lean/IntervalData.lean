module

public import Words

@[expose] public section

/-! Conventions for an interval inside the third block. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart
open Erdos406Runs.FirstZeroLow

variable {a J p n j h : ℕ} {w z : ℤ}

def CleanTo (n : ℕ) (z : ℤ) := Word n (z % 3^n)

def Visible (h n : ℕ) (z w : ℤ) :=
  CleanTo h z ∧ z / 3^h ≡ w [ZMOD (3:ℤ)^n]

def AtPower (a e : ℕ) (x : ℤ) :=
  0 < e ∧ Layer a e ∧ actual a e 0 % 3^a = x

def Pattern (w y c : ℤ) (j : ℕ) := w + aa j * y + cc j * c

/-- Each pair of input parameters prescribes the entire interval in all rows.
The exponent can exceed any limit. -/
def Realizes (a p J n : ℕ) (x c : ℤ) :=
  ∀ (w y : ℤ) (limit depth : ℕ), ∃ e > limit, AtPower a e x ∧
    (CleanTo n w → CleanTo depth (actual a e 0)) ∧
    ∀ j ≤ J, Visible (height a+p) n (actual a e j) (Pattern w y c j)

def First (a : ℕ) (x : ℤ) :=
  20 ≤ a ∧ Word a x ∧ x % 3 = 1 ∧ ∃ t : ℕ, a = 3*t+2 ∧ 3^t ≤ x ∧ x < 3^(t+1)

def Interior (a p J n : ℕ) (x c : ℤ) :=
  First a x ∧ p+n ≤ a ∧ Cut x.toNat (2*J) p n c

def Works (J n : ℕ) (c : ℤ) :=
  ∃ w y : ℤ, ∀ j ≤ J, CleanTo n (Pattern w y c j)

def Occurs (J n : ℕ) (c : ℤ) :=
  ∃ (a p : ℕ) (x : ℤ) (e : ℕ), 1 ≤ a ∧ p+n ≤ a ∧ AtPower a e x ∧
    Cut x.toNat (2*J) p n c ∧ ∀ j ≤ J, CleanTo (height a+p+n) (actual a e j)

lemma two (j : ℕ) : 2 * aa j + 1 = 3^j := by
  unfold aa
  exact_mod_cast twice j

lemma four (j : ℕ) : 4 * cc j = aa j * (aa j - 1) := curveValue j

lemma nextA (j : ℕ) : aa (j+1) = aa j + 3^j := by
  unfold aa
  exact_mod_cast up j

lemma nextC (j : ℕ) : cc (j+1) = cc j + 3^j * aa j := rfl

lemma coeff (j : ℕ) : (B j : ℤ) = aa j + 8 * cc j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [upB, nextA, nextC]
    push_cast
    rw [ih, ← show aa j = (A j:ℤ) from rfl]
    ring

lemma of_word (hw : Word n w) (h : ℕ) : CleanTo h w :=
  (hw.pad (show n ≤ n+h by omega)).residue (by omega)

lemma clean_at (hz : ∀ i < n, bit z i ≤ 1) : CleanTo n z := by
  refine ⟨Int.emod_nonneg _ (pos3i _).ne', Int.emod_lt_of_pos _ (pos3i _), ?_⟩
  intro i hi
  rw [bit_eq (z:=z) (n:=n) (Int.emod_emod ..) hi]
  exact hz i hi

lemma CleanTo.bit_le (hz : CleanTo n z) (i : ℕ) (hi : i < n) : bit z i ≤ 1 := by
  have h := Word.clean hz i hi
  rwa [bit_eq (z:=z) (n:=n) (Int.emod_emod ..) hi] at h

lemma visible_iff :
    Visible h n z w ↔ ∃ l, Word h l ∧ z ≡ l + 3^h*w [ZMOD (3:ℤ)^(h+n)] := by
  constructor
  · rintro ⟨hz,hq⟩
    refine ⟨z % 3^h,hz,?_⟩
    have a := (hq.mul_left' (c:=(3:ℤ)^h)).add_left (z%3^h)
    rwa [Int.emod_add_mul_ediv,←pow_add] at a
  · rintro ⟨l,hl,he⟩
    have e := he.of_dvd (pow_dvd_pow (3:ℤ) (show h ≤ h+n by omega))
    rw [pow_add] at he
    constructor
    · unfold CleanTo
      rw [e,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hl.nonneg hl.lt]
      exact hl
    · change _ % _ = _ % _
      rw [congrDivMod (pos3i h).ne' he, Int.add_mul_ediv_left _ _ (pos3i h).ne',
        Int.ediv_eq_zero_of_lt hl.nonneg hl.lt, zero_add]

lemma Visible.clean (hz : Visible h n z w) (hw : CleanTo n w) : CleanTo (h+n) z := by
  obtain ⟨l,hl,he⟩ := visible_iff.mp hz
  have hq : w ≡ w % 3^n [ZMOD (3:ℤ)^n] := (Int.emod_emod ..).symm
  have e := (hq.mul_left' (c:=(3:ℤ)^h)).add_left l
  rw [←pow_add] at e
  unfold CleanTo
  rw [he.trans e]
  exact of_word (hl.join hw) _

lemma Visible.attach (hz : Visible h n z w) {m : ℕ} {b : ℤ} (hb : Word m b) :
    Visible (m+h) n (b+3^m*z) w := by
  obtain ⟨l,hl,he⟩ := visible_iff.mp hz
  apply visible_iff.mpr
  refine ⟨_,hb.join hl,?_⟩
  have e := (he.mul_left' (c:=(3:ℤ)^m)).add_left b
  rwa [←pow_add, ←add_assoc, mul_add, ←mul_assoc, ←pow_add, ←add_assoc] at e

lemma Visible.congr (hz : Visible h n z w) {y : ℤ}
    (he : y ≡ z [ZMOD (3:ℤ)^(h+n)]) : Visible h n y w := by
  obtain ⟨l,hl,h⟩ := visible_iff.mp hz
  exact visible_iff.mpr ⟨l,hl,he.trans h⟩

end Erdos406Runs.Intervals
