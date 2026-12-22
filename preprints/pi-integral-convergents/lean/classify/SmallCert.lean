module

public import classify.Small

@[expose] public section

namespace PiSmall

def cover (lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n < hi → ∃ m, 0 < m ∧ test n m = true

theorem join {l m h : Nat} (a : cover l m) (b : cover m h) : cover l h := by
  intro n hn hn'
  by_cases ht : n < m
  · exact a n hn ht
  · exact b n (Nat.le_of_not_gt ht) hn'

def block (lo m : Nat) : Nat → Bool
  | 0 => true
  | k+1 => test (lo+k) m && block lo m k

theorem checked (lo m k : Nat) (hp : 0 < m) (h : block lo m k = true) :
    cover lo (lo+k) := by
  induction k with
  | zero =>
    intro n hn hl
    exact False.elim (Nat.not_lt_of_ge hn hl)
  | succ k ih =>
    rw [block, Bool.and_eq_true] at h
    intro n hn hl
    by_cases ht : n < lo+k
    · exact ih h.2 n hn ht
    · have he := Nat.le_antisymm (Nat.le_of_lt_succ hl) (Nat.le_of_not_gt ht)
      exact ⟨m, hp, he.symm ▸ h.1⟩
end PiSmall
