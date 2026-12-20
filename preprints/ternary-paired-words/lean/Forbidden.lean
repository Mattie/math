module

public import Language

@[expose] public section

/-!
Read from the left (least significant end). Each state records the
completions still possible, in addition to new matches starting anywhere
in the unread suffix. The proof checks both derivatives of every state.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace Erdos406Runs.Intervals.Paired

abbrev Test := List Bool → Prop

def bit (b : Bool) (P : Test) : Test
  | [] => False
  | a :: w => a = b ∧ P w

def anyTail : Test := fun _ => True

/-- Zero or more copies of b b (!b) (!b), followed by b b b. -/
def repeatBlock (b : Bool) : Nat → Test
  | 0 => bit b (bit b (bit b anyTail))
  | n+1 => bit b (bit b (bit (!b) (bit (!b) (repeatBlock b n))))

def loopTail (b : Bool) : Test := fun w => ∃ n, repeatBlock b n w

private theorem loop_eq (b : Bool) (w : List Bool) :
    loopTail b w ↔ bit b (bit b (bit b anyTail)) w ∨
      bit b (bit b (bit (!b) (bit (!b) (loopTail b)))) w := by
  have move (c : Bool) (f : Nat → Test) (u : List Bool) :
      (∃ n, bit c (f n) u) ↔ bit c (fun v => ∃ n, f n v) u := by
    cases u <;> simp [bit, exists_and_left]
  change (∃ n, repeatBlock b n w) ↔ _
  have split (P : Nat → Prop) : (∃ n, P n) ↔ P 0 ∨ ∃ n, P (n+1) := by
    constructor
    · rintro ⟨(_|n), h⟩
      · exact .inl h
      · exact .inr ⟨n,h⟩
    · rintro (h | ⟨n,h⟩)
      · exact ⟨0,h⟩
      · exact ⟨n+1,h⟩
  rw [split]
  simp only [repeatBlock, move]
  rfl

private theorem loop_nil (b : Bool) : ¬ loopTail b [] := by
  rw [loop_eq]
  simp [bit]

private theorem loop_cons (b a : Bool) (w : List Bool) :
    loopTail b (a :: w) ↔ (a = b ∧ bit b (bit b anyTail) w) ∨
      (a = b ∧ bit b (bit (!b) (bit (!b) (loopTail b))) w) := by
  rw [loop_eq]
  rfl

def somewhere (P : Test) : Test
  | [] => False
  | a :: w => P (a :: w) ∨ somewhere P w

def forbidden7 (w : List Bool) : Prop :=
  bit false (bit false (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail)))))))) w ∨
      bit true (bit true (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail)))))))) w ∨
      bit false (bit false (bit false (bit true (bit true (loopTail false))))) w ∨
      bit true (bit true (bit true (bit false (bit false (loopTail true))))) w

def risk7 (s : Nat) (w : List Bool) : Prop :=
  match s with
  | 0 => somewhere forbidden7 w
  | 1 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w
  | 2 => somewhere forbidden7 w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w
  | 3 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (loopTail false))) w
  | 4 => somewhere forbidden7 w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (loopTail true))) w
  | 5 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (loopTail false))) w ∨
      bit true (bit true (loopTail false)) w
  | 6 => somewhere forbidden7 w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w
  | 7 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w
  | 8 => somewhere forbidden7 w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (loopTail true))) w ∨
      bit false (bit false (loopTail true)) w
  | 9 => somewhere forbidden7 w ∨
      bit true (loopTail false) w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w
  | 10 => somewhere forbidden7 w ∨
      bit true (bit false (bit false (anyTail))) w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (loopTail true))) w
  | 11 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (loopTail false))) w ∨
      bit false (bit true (bit true (anyTail))) w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w
  | 12 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (loopTail true) w
  | 13 => somewhere forbidden7 w ∨
      loopTail false w ∨
      bit true (bit false (bit false (anyTail))) w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (loopTail true))) w
  | 14 => somewhere forbidden7 w ∨
      bit false (bit false (anyTail)) w ∨
      bit true (bit false (bit false (anyTail))) w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (loopTail true))) w ∨
      bit false (bit false (loopTail true)) w
  | 15 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (loopTail false))) w ∨
      bit true (bit true (loopTail false)) w ∨
      bit true (bit true (anyTail)) w ∨
      bit false (bit true (bit true (anyTail))) w
  | 16 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (loopTail false))) w ∨
      bit false (bit true (bit true (anyTail))) w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      loopTail true w
  | 17 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit false (bit false (anyTail)) w ∨
      bit false (bit true (bit true (loopTail false))) w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w
  | 18 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit false (anyTail) w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (loopTail true) w
  | 19 => somewhere forbidden7 w ∨
      bit false (bit false (anyTail)) w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (loopTail true))) w ∨
      bit false (bit false (loopTail true)) w
  | 20 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (loopTail false))) w ∨
      bit true (bit true (loopTail false)) w ∨
      bit true (bit true (anyTail)) w
  | 21 => somewhere forbidden7 w ∨
      bit true (loopTail false) w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w ∨
      bit true (anyTail) w
  | 22 => somewhere forbidden7 w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w ∨
      bit true (bit true (anyTail)) w ∨
      bit true (bit false (bit false (loopTail true))) w
  | 23 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (loopTail false))) w ∨
      bit false (anyTail) w ∨
      bit true (bit true (loopTail false)) w ∨
      bit false (bit true (bit true (anyTail))) w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w
  | 24 => True
  | 25 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit false (anyTail) w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (loopTail true) w
  | 26 => somewhere forbidden7 w ∨
      bit true (loopTail false) w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w ∨
      bit true (anyTail) w
  | 27 => somewhere forbidden7 w ∨
      bit true (bit false (bit false (anyTail))) w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (loopTail true))) w ∨
      bit true (anyTail) w ∨
      bit false (bit false (loopTail true)) w
  | 28 => somewhere forbidden7 w ∨
      bit true (loopTail false) w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit false (bit false (bit false (bit true (bit true (anyTail)))))) w ∨
      bit true (bit false (bit false (bit false (bit false (bit true (bit true (anyTail))))))) w ∨
      bit true (bit true (bit false (bit false (loopTail true)))) w
  | 29 => somewhere forbidden7 w ∨
      bit false (bit true (bit true (bit true (bit false (bit false (anyTail)))))) w ∨
      bit false (bit true (bit true (bit true (bit true (bit false (bit false (anyTail))))))) w ∨
      bit false (bit false (bit true (bit true (loopTail false)))) w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (loopTail true) w
  | _ => True

private theorem stepRisk7 (s : Nat) (hs : s < 30) (a : Bool) (w : List Bool) :
    risk7 s (a :: w) ↔ risk7 (advance 7 s a) w := by
  have cases_s : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 := by omega
  rcases cases_s with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · cases a
    · change risk7 0 (false :: w) ↔ risk7 1 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 0 (true :: w) ↔ risk7 2 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 1 (false :: w) ↔ risk7 3 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 1 (true :: w) ↔ risk7 2 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 2 (false :: w) ↔ risk7 1 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 2 (true :: w) ↔ risk7 4 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 3 (false :: w) ↔ risk7 5 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 3 (true :: w) ↔ risk7 6 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 4 (false :: w) ↔ risk7 7 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 4 (true :: w) ↔ risk7 8 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 5 (false :: w) ↔ risk7 5 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 5 (true :: w) ↔ risk7 9 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 6 (false :: w) ↔ risk7 1 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 6 (true :: w) ↔ risk7 10 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 7 (false :: w) ↔ risk7 11 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 7 (true :: w) ↔ risk7 2 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 8 (false :: w) ↔ risk7 12 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 8 (true :: w) ↔ risk7 8 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 9 (false :: w) ↔ risk7 1 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 9 (true :: w) ↔ risk7 13 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 10 (false :: w) ↔ risk7 7 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 10 (true :: w) ↔ risk7 14 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 11 (false :: w) ↔ risk7 15 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 11 (true :: w) ↔ risk7 6 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 12 (false :: w) ↔ risk7 16 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 12 (true :: w) ↔ risk7 2 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 13 (false :: w) ↔ risk7 17 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 13 (true :: w) ↔ risk7 14 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 14 (false :: w) ↔ risk7 18 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 14 (true :: w) ↔ risk7 19 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 15 (false :: w) ↔ risk7 20 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 15 (true :: w) ↔ risk7 21 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 16 (false :: w) ↔ risk7 15 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 16 (true :: w) ↔ risk7 22 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 17 (false :: w) ↔ risk7 23 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 17 (true :: w) ↔ risk7 2 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 18 (false :: w) ↔ risk7 24 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 18 (true :: w) ↔ risk7 2 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 19 (false :: w) ↔ risk7 25 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 19 (true :: w) ↔ risk7 8 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 20 (false :: w) ↔ risk7 5 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 20 (true :: w) ↔ risk7 26 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 21 (false :: w) ↔ risk7 1 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 21 (true :: w) ↔ risk7 24 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 22 (false :: w) ↔ risk7 1 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 22 (true :: w) ↔ risk7 27 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 23 (false :: w) ↔ risk7 24 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 23 (true :: w) ↔ risk7 28 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 24 (false :: w) ↔ risk7 24 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 24 (true :: w) ↔ risk7 24 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 25 (false :: w) ↔ risk7 24 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 25 (true :: w) ↔ risk7 2 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 26 (false :: w) ↔ risk7 1 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 26 (true :: w) ↔ risk7 24 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 27 (false :: w) ↔ risk7 29 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 27 (true :: w) ↔ risk7 24 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 28 (false :: w) ↔ risk7 1 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 28 (true :: w) ↔ risk7 13 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk7 29 (false :: w) ↔ risk7 16 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk7 29 (true :: w) ↔ risk7 2 w
      simp only [risk7, somewhere.eq_2, forbidden7, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only

private theorem riskEnd7 (s : Nat) (hs : s < 30) :
    risk7 s [] ↔ s = 24 := by
  have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 := by omega
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [risk7, somewhere, bit, loop_nil]

private theorem runRisk7 (w : List Bool) (s : Nat) (hs : s < 30) :
    risk7 s w ↔ w.foldl (advance 7) s = 24 := by
  induction w generalizing s with
  | nil => exact riskEnd7 s hs
  | cons a w ih =>
    rw [stepRisk7 s hs, List.foldl_cons]
    apply ih
    have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 := by omega
    rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> cases a <;> decide

theorem avoidance7 (w : List Bool) :
    accepts 7 w ↔ ¬ somewhere forbidden7 (paddedWord w) := by
  have e : somewhere forbidden7 (paddedWord w) ↔
      (paddedWord w).foldl (advance 7) 0 = 24 := runRisk7 (paddedWord w) 0 (by decide)
  rw [e]
  simp only [accepts, paddedWord, List.foldl_append, start, finish, bne_iff_ne]
  rfl

def forbidden8 (w : List Bool) : Prop :=
  bit false (bit false (bit false (bit true (bit true (anyTail))))) w ∨
      bit false (bit false (bit true (bit true (bit true (anyTail))))) w ∨
      bit true (bit true (bit true (bit false (bit false (anyTail))))) w ∨
      bit true (bit true (bit false (bit false (bit false (anyTail))))) w

def risk8 (s : Nat) (w : List Bool) : Prop :=
  match s with
  | 0 => somewhere forbidden8 w
  | 1 => somewhere forbidden8 w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit true (bit true (bit true (anyTail)))) w
  | 2 => somewhere forbidden8 w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (bit false (anyTail)))) w
  | 3 => somewhere forbidden8 w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit true (bit true (bit true (anyTail)))) w ∨
      bit false (bit true (bit true (anyTail))) w ∨
      bit true (bit true (bit true (anyTail))) w
  | 4 => somewhere forbidden8 w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (anyTail))) w ∨
      bit false (bit false (bit false (anyTail))) w
  | 5 => somewhere forbidden8 w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit true (bit true (bit true (anyTail)))) w ∨
      bit false (bit true (bit true (anyTail))) w ∨
      bit true (bit true (bit true (anyTail))) w ∨
      bit true (bit true (anyTail)) w
  | 6 => somewhere forbidden8 w ∨
      bit true (bit true (anyTail)) w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (bit false (anyTail)))) w
  | 7 => somewhere forbidden8 w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit true (bit true (bit true (anyTail)))) w ∨
      bit false (bit false (anyTail)) w
  | 8 => somewhere forbidden8 w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (anyTail))) w ∨
      bit false (bit false (bit false (anyTail))) w ∨
      bit false (bit false (anyTail)) w
  | 9 => somewhere forbidden8 w ∨
      bit true (anyTail) w ∨
      bit true (bit true (anyTail)) w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (bit false (anyTail)))) w
  | 10 => somewhere forbidden8 w ∨
      bit true (anyTail) w ∨
      bit true (bit true (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (bit false (anyTail)))) w ∨
      bit true (bit false (bit false (anyTail))) w ∨
      bit false (bit false (bit false (anyTail))) w
  | 11 => somewhere forbidden8 w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit true (bit true (bit true (anyTail)))) w ∨
      bit false (bit true (bit true (anyTail))) w ∨
      bit true (bit true (bit true (anyTail))) w ∨
      bit false (anyTail) w
  | 12 => somewhere forbidden8 w ∨
      bit false (bit false (bit true (bit true (anyTail)))) w ∨
      bit false (bit true (bit true (bit true (anyTail)))) w ∨
      bit false (bit false (anyTail)) w ∨
      bit false (anyTail) w
  | 13 => True
  | _ => True

private theorem stepRisk8 (s : Nat) (hs : s < 14) (a : Bool) (w : List Bool) :
    risk8 s (a :: w) ↔ risk8 (advance 8 s a) w := by
  have cases_s : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 := by omega
  rcases cases_s with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · cases a
    · change risk8 0 (false :: w) ↔ risk8 1 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 0 (true :: w) ↔ risk8 2 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 1 (false :: w) ↔ risk8 3 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 1 (true :: w) ↔ risk8 2 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 2 (false :: w) ↔ risk8 1 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 2 (true :: w) ↔ risk8 4 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 3 (false :: w) ↔ risk8 5 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 3 (true :: w) ↔ risk8 6 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 4 (false :: w) ↔ risk8 7 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 4 (true :: w) ↔ risk8 8 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 5 (false :: w) ↔ risk8 5 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 5 (true :: w) ↔ risk8 9 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 6 (false :: w) ↔ risk8 1 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 6 (true :: w) ↔ risk8 10 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 7 (false :: w) ↔ risk8 11 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 7 (true :: w) ↔ risk8 2 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 8 (false :: w) ↔ risk8 12 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 8 (true :: w) ↔ risk8 8 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 9 (false :: w) ↔ risk8 1 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 9 (true :: w) ↔ risk8 13 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 10 (false :: w) ↔ risk8 7 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 10 (true :: w) ↔ risk8 13 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 11 (false :: w) ↔ risk8 13 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 11 (true :: w) ↔ risk8 6 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 12 (false :: w) ↔ risk8 13 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 12 (true :: w) ↔ risk8 2 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
  · cases a
    · change risk8 13 (false :: w) ↔ risk8 13 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only
    · change risk8 13 (true :: w) ↔ risk8 13 w
      simp only [risk8, somewhere.eq_2, forbidden8, bit.eq_2, loop_cons, anyTail, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, and_true, or_false, false_or, or_true, true_or, eq_self] <;> grind only

private theorem riskEnd8 (s : Nat) (hs : s < 14) :
    risk8 s [] ↔ s = 13 := by
  have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 := by omega
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [risk8, somewhere, bit, loop_nil]

private theorem runRisk8 (w : List Bool) (s : Nat) (hs : s < 14) :
    risk8 s w ↔ w.foldl (advance 8) s = 13 := by
  induction w generalizing s with
  | nil => exact riskEnd8 s hs
  | cons a w ih =>
    rw [stepRisk8 s hs, List.foldl_cons]
    apply ih
    have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 := by omega
    rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> cases a <;> decide

theorem avoidance8 (w : List Bool) :
    accepts 8 w ↔ ¬ somewhere forbidden8 (paddedWord w) := by
  have e : somewhere forbidden8 (paddedWord w) ↔
      (paddedWord w).foldl (advance 8) 0 = 13 := runRisk8 (paddedWord w) 0 (by decide)
  rw [e]
  simp only [accepts, paddedWord, List.foldl_append, start, finish, bne_iff_ne]
  rfl

end Erdos406Runs.Intervals.Paired

