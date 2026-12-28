module

public import Universal
public import CarryWords

@[expose] public section

/-! A coefficient with two ones can occur through any prescribed finite chain
when the two ones are sufficiently far apart. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired
open Erdos406Runs.Witness

/-- The two copies of a block of `2*j` ones start at positions zero and `2*d`. -/
theorem works_spaced {J d : ℕ} (hJ : J ≤ d) (n : ℕ) :
    Works J n (8*(1+9^d)) := by
  let p : ℤ := 1+9^d
  refine ⟨0, 4*p, fun j hj => ?_⟩
  let r : ℤ := 4*aa j + 8*cc j
  have hr : Word (2*j) r := ones_word (by
    calc
      2*r+1 = (2*aa j+1)^2 := by dsimp [r]; linear_combination 4 * four j
      _ = 3^(2*j) := by rw [two, mul_comm 2 j, pow_mul])
  have hword := (hr.pad (show 2*j ≤ 2*d by omega)).join hr
  have he : Pattern 0 (4*p) (8*p) j = r + 3^(2*d)*r := by
    have h9 : (3:ℤ)^(2*d) = 9^d := by rw [pow_mul]; norm_num
    rw [Pattern, h9]
    dsimp [p, r]
    ring
  change CleanTo n (Pattern 0 (4*p) (8*p) j)
  rw [he]
  exact of_word hword n

theorem occurs_spaced {J n d : ℕ} (hJ : J ≤ d) (hn : 0 < n) :
    Occurs J n (8*(1+9^d)) :=
  sufficient hn (works_spaced hJ n)

/-- Two true letters at positions zero and `d`, for positive `d`. -/
def spacedWord (d : ℕ) : List Bool := true :: (List.replicate (d-1) false ++ [true])

theorem spacedWord_count (d : ℕ) : (spacedWord d).count true = 2 := by
  simp [spacedWord, List.count_replicate]

theorem spacedWord_length {d : ℕ} (hd : 1 ≤ d) : (spacedWord d).length = d+1 := by
  simp [spacedWord]
  omega

private theorem coefficient_last_one (k : ℕ) :
    coefficient (List.replicate k false ++ [true]) = 8*9^k := by
  induction k with
  | zero => decide
  | succ k hk =>
    rw [List.replicate_succ, List.cons_append, coefficient, hk, pow_succ]
    simp
    ring

theorem coefficient_spacedWord {d : ℕ} (hd : 1 ≤ d) :
    coefficient (spacedWord d) = 8*(1+9^d) := by
  rw [spacedWord, coefficient, coefficient_last_one,
    show d = (d-1)+1 by omega, pow_succ]
  simp
  ring

theorem occurs_spacedWord {J n d : ℕ} (hd : 1 ≤ d) (hJ : J ≤ d) (hn : 0 < n) :
    Occurs J n (coefficient (spacedWord d)) := by
  rw [coefficient_spacedWord hd]
  exact occurs_spaced hJ hn

theorem exists_two_ones_occurs (J : ℕ) :
    ∃ w : List Bool, w.count true = 2 ∧ ∀ n > 0, Occurs J n (coefficient w) := by
  refine ⟨spacedWord (max 1 J), spacedWord_count _, fun n hn => ?_⟩
  exact occurs_spacedWord (le_max_left _ _) (le_max_right _ _) hn

end Erdos406Runs.Intervals.Paired
