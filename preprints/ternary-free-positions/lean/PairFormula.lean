module

public import Words

@[expose] public section

/-! A local rule for the six changes in one ternary column. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired
open Erdos406Runs.Witness

def digit (b : Bool) : ℤ := if b then 1 else 0
def even (a b c d : Bool) := digit ((a && c) || (b && d))
def odd (a b c d : Bool) := digit ((a != c) || (a && b && c && d))

def fits (p q r s t u : ℤ) : Prop :=
  ∃ b : Bool, let a := digit b + p
              let c := a+q
              let d := c+r
              let e := d+s
              let f := e+t
              let g := f+u
              (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) ∧ (0 ≤ d ∧ d ≤ 1) ∧
              (0 ≤ e ∧ e ≤ 1) ∧ (0 ≤ f ∧ f ≤ 1) ∧ (0 ≤ g ∧ g ≤ 1)

instance (p q r s t u : ℤ) : Decidable (fits p q r s t u) := by
  unfold fits
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem allColumns : ∀ a b c d e f g : Bool,
    fits (digit a - even a b c d) (digit b - odd b c d e)
         (digit c - even b c d e) (digit d - odd c d e f)
         (digit e - even c d e f) (digit f - odd d e f g) ∧
    fits (digit a - odd a b c d) (digit b - even a b c d)
         (digit c - odd b c d e) (digit d - even b c d e)
         (digit e - odd c d e f) (digit f - even c d e f) := by
  decide +kernel

abbrev Bits := ℤ → Bool
def double (f : Bits) (k : ℤ) := digit (f (k/2))
def mask (f : Bits) (k : ℤ) :=
  let i := k/2
  (if k%2 = 0 then even else odd) (f i) (f (i-1)) (f (i-2)) (f (i-3))
def change (f : Bits) (k : ℤ) (j : ℕ) :=
  double f (k-2*j) - mask f (k-j)
def walk (f : Bits) (k : ℤ) (b : ℤ) : ℕ → ℤ
  | 0 => b
  | j+1 => walk f k b j + change f k j

variable (f : Bits)

lemma changeEven (i : ℤ) (j : ℕ) :
    change f (2*i) j = digit (f (i-j)) -
      (if j%2=0 then even else odd)
        (f (i-((j:ℤ)+1)/2)) (f (i-((j:ℤ)+1)/2-1))
        (f (i-((j:ℤ)+1)/2-2)) (f (i-((j:ℤ)+1)/2-3)) := by
  unfold change double mask
  dsimp only
  rw [show (2*i-2*j)/2 = i-j by omega,
      show (2*i-j)/2 = i-((j:ℤ)+1)/2 by omega,
      if_congr (show (2*i-j)%2=0 ↔ j%2=0 by omega) rfl rfl]

lemma changeOdd (i : ℤ) (j : ℕ) :
    change f (2*i+1) j = digit (f (i-j)) -
      (if j%2=0 then odd else even)
        (f (i-(j:ℤ)/2)) (f (i-(j:ℤ)/2-1))
        (f (i-(j:ℤ)/2-2)) (f (i-(j:ℤ)/2-3)) := by
  unfold change double mask
  dsimp only
  rw [show (2*i+1-2*j)/2 = i-j by omega,
      show (2*i+1-j)/2 = i-(j:ℤ)/2 by omega]
  by_cases h : j%2=0
  · rw [ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_left (by omega), ite_eq_right h]

lemma fitsChange (k : ℤ) : fits (change f k 0) (change f k 1) (change f k 2)
    (change f k 3) (change f k 4) (change f k 5) := by
  let i := k/2
  have h := allColumns (f i) (f (i-1)) (f (i-2)) (f (i-3)) (f (i-4)) (f (i-5)) (f (i-6))
  rcases (show k = 2*i ∨ k = 2*i+1 by unfold i; omega) with h' | h'
  · rw [h']
    norm_num [changeEven, sub_sub]
    exact h.1
  · rw [h']
    norm_num [changeOdd, sub_sub]
    exact h.2

theorem column (k : ℤ) :
    ∃ b : ℤ, ∀ j ≤ 6, 0 ≤ walk f k b j ∧ walk f k b j ≤ 1 := by
  obtain ⟨b,h⟩ := fitsChange f k
  refine ⟨digit b,?_⟩
  intro j hj
  have hb : 0 ≤ digit b ∧ digit b ≤ 1 := by cases b <;> decide
  dsimp only at h
  interval_cases j <;> simp only [walk] <;> tauto

end Erdos406Runs.Intervals.Paired
