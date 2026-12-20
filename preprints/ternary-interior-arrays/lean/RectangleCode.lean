module

public import Rectangles
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! Coding the cyclic pair by the choice with a zero in its bit string. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

abbrev Digit (n : ℕ) := Fin (3^n)
abbrev ArrayWords (J n : ℕ) := Fin (J+1) → Digit n
abbrev Choices (J : ℕ) := { b : Fin J → Bool // b ≠ fun _ => true }
abbrev Code (J n : ℕ) := Digit n × Digit n × Choices J

variable {J n i : ℕ} {c w : ℤ}

def reduce (n : ℕ) (w : ℤ) : Digit n :=
  ⟨(w % 3^n).toNat,by
    have h := Int.emod_lt_of_pos w (pos3i n)
    have p := pos3i n
    exact Int.toNat_lt (Int.emod_nonneg _ p.ne') |>.mpr (by simpa)⟩

def row (W : ArrayWords J n) (j : ℕ) : ℤ :=
  if h : j < J+1 then (W ⟨j,h⟩ : ℕ) else 0

def symbol (b : Choices J) (i : ℕ) : ℤ :=
  if h : i < J then Paired.digit (b.val ⟨i,h⟩) else 0

def raw (c : ℤ) (k : Code J n) : ℕ → ℤ
  | 0 => (k.1 : ℕ)
  | j+1 => 3*raw c k j + (k.2.1 : ℕ) + symbol k.2.2 j + slope j*c

def encode (c : ℤ) (k : Code J n) : ArrayWords J n :=
  fun i => reduce n (raw c k i.val)

lemma reduced (n : ℕ) (w : ℤ) :
    ((reduce n w).val : ℤ) ≡ w [ZMOD (3:ℤ)^n] := by
  unfold reduce
  dsimp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (pos3i _).ne')]
  exact Int.mod_modEq .. 

lemma finEq {a b : Digit n} (h : (a.val:ℤ) ≡ b.val [ZMOD (3:ℤ)^n]) : a = b := by
  have ha : (a.val:ℤ) < 3^n := by exact_mod_cast a.isLt
  have hb : (b.val:ℤ) < 3^n := by exact_mod_cast b.isLt
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) ha,Int.emod_eq_of_lt (by omega) hb] at h
  exact Fin.ext (by omega)

lemma bounded (b : Choices J) (i : ℕ) : 0 ≤ symbol b i ∧ symbol b i ≤ 1 := by
  unfold symbol Paired.digit
  split_ifs <;> decide

lemma hasZero (b : Choices J) : ∃ j < J, symbol b j = 0 := by
  by_contra no
  apply b.property
  funext i
  have ne : symbol b i.val ≠ 0 := fun h => no ⟨_,i.isLt,h⟩
  simpa [symbol,i.isLt,Paired.digit] using ne

lemma choiceEq {b b' : Choices J} (e : ∀ i < J, symbol b i = symbol b' i) :
    b=b' := by
  apply Subtype.ext
  funext i
  have h := e i.val i.isLt
  simp only [symbol,i.isLt,↓reduceDIte,Fin.eta,Paired.digit] at h
  cases a : b.val i <;> cases a' : b'.val i <;> simp_all

lemma canonical (hn : 0 < n) {d d' : Digit n} {b b' : Choices J}
    (e : ∀ i < J, (d.val:ℤ) + symbol b i ≡ d'.val + symbol b' i [ZMOD (3:ℤ)^n]) :
    d=d' ∧ b=b' := by
  obtain ⟨i,hi,a⟩ := hasZero b
  obtain ⟨j,hj,a'⟩ := hasZero b'
  have l := bounded b' i
  have r := bounded b j
  have p : (3:ℤ) ∣ 3^n := pow_dvd_pow _ (show 1 ≤ n from hn)
  have m := (e i hi).of_dvd p
  have q := (e j hj).of_dvd p
  unfold Int.ModEq at m q
  have t : symbol b' i = 0 := by omega
  have eq := e i hi
  rw [a,t,add_zero,add_zero] at eq
  have dd := finEq eq
  subst d'
  refine ⟨rfl,choiceEq ?_⟩
  intro k hk
  have h := (Int.ModEq.add_left_cancel' _ (e k hk)).of_dvd p
  have := bounded b k
  have := bounded b' k
  unfold Int.ModEq at h
  omega

lemma encodeRow (c : ℤ) (k : Code J n) (hi : i ≤ J) :
    row (encode c k) i ≡ raw c k i [ZMOD (3:ℤ)^n] := by
  rw [row,dite_eq_left (show i < J+1 by omega)]
  exact reduced _ _

lemma codeShape (c : ℤ) (k : Code J n) : Shape J n c (row (encode c k)) := by
  refine ⟨k.2.1.val, symbol k.2.2,?_⟩
  intro j hj
  refine ⟨bounded _ _,?_⟩
  apply ((encodeRow c k hj).sub ((encodeRow c k hj.le).mul_left 3)).trans
  rw [raw]
  convert Int.ModEq.refl ((k.2.1.val:ℤ)+symbol k.2.2 j+slope j*c) using 1
  ring

end Erdos406Runs.Intervals
