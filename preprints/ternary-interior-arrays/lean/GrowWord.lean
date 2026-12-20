module

public import FirstZeroLow

@[expose] public section

/-! Appending copies of a pair to each part of a ternary word.
The parts may grow by different amounts. -/
set_option autoImplicit false
namespace Erdos406Runs.GrowWord
open Erdos406Runs.FirstZeroLow

def dig (v i : Nat) := v / 3^i % 3
theorem pos (n : Nat) : 0 < 3^n := Nat.pow_pos (by decide)

theorem low {p i : Nat} (v z : Nat) (hi : i < p) :
    dig (v+3^p*z) i = dig v i := by
  have hd : 3^i*3 ∣ 3^p := by rw [←Nat.pow_succ]; exact Nat.pow_dvd_pow _ hi
  unfold dig
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self v,
      ← Nat.mod_mod_of_dvd _ hd,Nat.add_mul_mod_self_left,Nat.mod_mod_of_dvd _ hd]

theorem cut {p v : Nat} (hv : v < 3^p) (z i : Nat) :
    dig (v+3^p*z) (p+i) = dig z i := by
  unfold dig
  rw [Nat.pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (pos _),
      Nat.div_eq_of_lt hv,Nat.zero_add]

theorem join {p v d z : Nat} (hv : v < 3^p) (a : Clean p v) (b : Clean d z) :
    Clean (p+d) (v+3^p*z) := by
  intro i hi
  change dig _ i ≤ 1
  by_cases h : i < p
  · rw [low _ _ h]
    exact a i h
  obtain ⟨r,rfl⟩ : ∃ r, i = p+r := ⟨i-p,by omega⟩
  rw [cut hv]
  exact b r (by omega)

def good : Nat → Nat → Bool
  | 0, _ => true
  | n+1, y => decide (y%3 ≤ 1) && good n (y/3)

theorem checkClean {n y : Nat} (h : good n y = true) : Clean n y := by
  induction n generalizing y with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [good,Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => simpa using of_decide_eq_true h.1
    | succ i =>
      have a := ih h.2 i (by omega)
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul]
      exact a

def copies (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => d + 9*copies d n

theorem eight (d n : Nat) : 8*copies d n + d = d*3^(2*n) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies,Nat.mul_succ,Nat.pow_add]
    rw [←Nat.mul_assoc d,← ih]
    omega

theorem copiesBound {d : Nat} (h : d ≤ 8) (n : Nat) : copies d n < 3^(2*n) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies,Nat.mul_succ,Nat.pow_add]
    omega

theorem copiesClean {d : Nat} (h : good 2 d = true) (small : d ≤ 8) (n : Nat) :
    Clean (2*n) (copies d n) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [copies,Nat.mul_succ,Nat.add_comm]
    exact join (by change d < 9; omega) (checkClean h) ih

structure Part where
  base : Nat
  word : Nat
  pair : Nat
  deriving Inhabited, DecidableEq, Repr

abbrev Extra := Nat → Nat
def size (u : Extra) (b : Part) := b.base + 2*u b.base
def value (u : Extra) (b : Part) := b.word + 3^b.base * copies b.pair (u b.base)
def valid (b : Part) := decide (b.word < 3^b.base ∧ b.pair ≤ 8)
def clear (b : Part) := good b.base b.word && good 2 b.pair

theorem margin {b : Part} (u : Extra) (h : valid b = true) :
    value u b + (3^b.base - b.word) ≤ 3^size u b := by
  obtain ⟨a,d⟩ := of_decide_eq_true h
  have le := Nat.mul_le_mul_left (3^b.base) (Nat.succ_le_of_lt (copiesBound d (u b.base)))
  rw [Nat.mul_succ] at le
  unfold value size
  rw [Nat.pow_add]
  omega

theorem partBound {b : Part} (u : Extra) (h : valid b = true) :
    value u b < 3^size u b := by
  have h0 := (of_decide_eq_true h).1
  have h1 := margin u h
  omega

theorem partClean {b : Part} (u : Extra) (h : valid b = true) (c : clear b = true) :
    Clean (size u b) (value u b) := by
  obtain ⟨a,d⟩ := of_decide_eq_true h
  rw [clear,Bool.and_eq_true] at c
  exact join a (checkClean c.1) (copiesClean c.2 d _)

theorem partEq {b : Part} (u : Extra) {c prev : Int}
    (eq : 8*(b.word:Int) = c-prev+b.pair*3^b.base) :
    8*(value u b : Int) = c-prev+b.pair*(3:Int)^size u b := by
  have h := congrArg (fun n : Nat => (n:Int)) (eight b.pair (u b.base))
  simp at h
  unfold value size
  rw [Int.pow_add]
  simp
  grind only

def span (u : Extra) : List Part → Nat
  | [] => 0
  | b :: bs => size u b + span u bs

def number (u : Extra) : List Part → Nat
  | [] => 0
  | b :: bs => value u b + 3^size u b * number u bs

theorem span_append (u : Extra) (bs cs : List Part) :
    span u (bs++cs) = span u bs + span u cs := by
  induction bs with
  | nil => simp [span]
  | cons b bs ih => simp [span,ih,Nat.add_assoc]

theorem number_append (u : Extra) (bs cs : List Part) :
    number u (bs++cs) = number u bs + 3^span u bs * number u cs := by
  induction bs with
  | nil => simp [span,number]
  | cons b bs ih =>
    rw [List.cons_append, number, ih, number,span,Nat.pow_add]
    grind only

theorem bound {bs : List Part} (u : Extra) (h : bs.all valid = true) :
    number u bs < 3^span u bs := by
  induction bs with
  | nil => simp [number,span]
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have lt := partBound u h.1
    have le := Nat.mul_le_mul_left (3^size u b) (Nat.succ_le_of_lt (ih h.2))
    rw [Nat.mul_succ] at le
    rw [number,span,Nat.pow_add]
    omega

theorem fullClean {bs : List Part} (u : Extra) (h : bs.all valid = true)
    (c : bs.all clear = true) : Clean (span u bs) (number u bs) := by
  induction bs with
  | nil => intro i hi; simp [span] at hi
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h c
    exact join (partBound u h.1) (partClean u h.1 c.1) (ih h.2 c.2)

theorem longer {v n k : Nat} (lt : v < 3^k) (clean : Clean k v) : Clean n v := by
  intro i hi
  by_cases l : i < k
  · exact clean i l
  · have h := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt l))
    rw [Nat.div_eq_of_lt h]
    decide

end Erdos406Runs.GrowWord
