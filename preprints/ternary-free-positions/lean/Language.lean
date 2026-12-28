module

public import Init

@[expose] public section

/-! Prefix matching for the two padded languages. Bits are read low end first.
State 0 is the empty prefix set with the empty match active. States are
numbered in breadth-first order, visiting false before true. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired

def step7 (s : Nat) (b : Bool) : Nat :=
  match s with
  | 0 => if b then 2 else 1
  | 1 => if b then 2 else 3
  | 2 => if b then 4 else 1
  | 3 => if b then 6 else 5
  | 4 => if b then 8 else 7
  | 5 => if b then 9 else 5
  | 6 => if b then 10 else 1
  | 7 => if b then 2 else 11
  | 8 => if b then 8 else 12
  | 9 => if b then 13 else 1
  | 10 => if b then 14 else 7
  | 11 => if b then 6 else 15
  | 12 => if b then 2 else 16
  | 13 => if b then 14 else 17
  | 14 => if b then 19 else 18
  | 15 => if b then 21 else 20
  | 16 => if b then 22 else 15
  | 17 => if b then 2 else 23
  | 18 => if b then 2 else 24
  | 19 => if b then 8 else 25
  | 20 => if b then 26 else 5
  | 21 => if b then 24 else 1
  | 22 => if b then 27 else 1
  | 23 => if b then 28 else 24
  | 24 => if b then 24 else 24
  | 25 => if b then 2 else 24
  | 26 => if b then 24 else 1
  | 27 => if b then 24 else 29
  | 28 => if b then 13 else 1
  | 29 => if b then 2 else 16
  | _ => 24

def step8 (s : Nat) (b : Bool) : Nat :=
  match s with
  | 0 => if b then 2 else 1
  | 1 => if b then 2 else 3
  | 2 => if b then 4 else 1
  | 3 => if b then 6 else 5
  | 4 => if b then 8 else 7
  | 5 => if b then 9 else 5
  | 6 => if b then 10 else 1
  | 7 => if b then 2 else 11
  | 8 => if b then 8 else 12
  | 9 => if b then 13 else 1
  | 10 => if b then 13 else 7
  | 11 => if b then 6 else 13
  | 12 => if b then 2 else 13
  | 13 => if b then 13 else 13
  | _ => 13

def advance (J s : Nat) (b : Bool) : Nat :=
  if J = 7 then step7 s b else step8 s b

def start (J : Nat) : Nat := [false, false, false].foldl (advance J) 0

def finish (J s : Nat) : Bool :=
  [false, false, false].foldl (advance J) s != (if J = 7 then 24 else 13)

def accepts (J : Nat) (w : List Bool) : Prop :=
  finish J (w.foldl (advance J) (start J)) = true

def paddedWord (w : List Bool) : List Bool :=
  [false, false, false] ++ w ++ [false, false, false]

/-- The two contexts distinguish an arbitrarily long block of pairs. -/
def bridge : Nat → List Bool
  | 0 => [true, true]
  | n+1 => bridge n ++ [false, false, true, true]

private theorem cycles (n : Nat) :
    (bridge n).foldl (advance 7) (start 7) = 13 ∧
    (bridge n).foldl (advance 7) 3 = 10 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [bridge, List.foldl_append, List.foldl_append, ih.1, ih.2]
    exact ⟨rfl, rfl⟩


private theorem short_context (x w : List Bool) (h : x.length < w.length + 6)
    (hx : List.IsInfix x (paddedWord w)) :
    List.IsInfix x (paddedWord ([true,false,false] ++ w)) ∨
    List.IsInfix x (paddedWord (w ++ [false,false,true])) := by
  obtain ⟨a,b,he⟩ := hx
  cases a with
  | cons d a =>
    left
    have ht := congrArg List.tail he
    change a ++ x ++ b = [false,false] ++ w ++ [false,false,false] at ht
    refine ⟨[false,false,false,true] ++ a, b, ?_⟩
    rw [List.append_assoc _ a x, List.append_assoc _ (a ++ x) b, ht]
    rfl
  | nil =>
    cases b with
    | nil =>
      simp only [List.nil_append, List.append_nil] at he
      simp [he, paddedWord] at h
    | cons d b =>
      right
      have ht := congrArg List.dropLast he
      simp only [List.nil_append, paddedWord, List.dropLast_append_cons] at ht
      refine ⟨[], (d :: b).dropLast ++ [true,false,false,false], ?_⟩
      rw [List.nil_append, ← List.append_assoc, ht]
      simp [paddedWord, List.append_assoc]

/-- No set of factors of bounded length characterizes acceptance at eight rows,
even with the three zero letters at both ends. -/
theorem no_bounded_factors (k : Nat) (F : List Bool → Prop)
    (bound : ∀ x, F x → x.length ≤ k) :
    ¬ ∀ w, accepts 7 w ↔ ∀ x, F x → ¬ List.IsInfix x (paddedWord w) := by
  intro rule
  have size : (bridge k).length = 2 + 4*k := by
    clear bound rule
    induction k with
    | zero => rfl
    | succ n ih => simp only [bridge, List.length_append, ih, List.length_cons,
                               List.length_nil]; omega
  have bad : ¬ accepts 7 (bridge k) := by
    unfold accepts
    rw [(cycles k).1]
    decide
  have hl : accepts 7 ([true,false,false] ++ bridge k) := by
    unfold accepts
    rw [List.foldl_append]
    change finish 7 ((bridge k).foldl (advance 7) 3) = true
    rw [(cycles k).2]
    rfl
  have hr : accepts 7 (bridge k ++ [false,false,true]) := by
    unfold accepts
    rw [List.foldl_append, (cycles k).1]
    rfl
  apply bad
  apply (rule _).2
  intro x hf hx
  have := bound x hf
  rcases short_context x (bridge k) (by omega) hx with h | h
  · exact (rule _).1 hl x hf h
  · exact (rule _).1 hr x hf h

end Erdos406Runs.Intervals.Paired

