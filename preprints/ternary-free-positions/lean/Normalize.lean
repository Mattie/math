module

public import Carry

@[expose] public section

/-! The certificate can choose any order and multiplicity for a carry set. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired

theorem mem_interleave (s : State) (k : Nat) (xs ys : Bundle) :
    s ∈ interleave k xs ys ↔ s ∈ xs ∨ s ∈ ys := by
  induction k generalizing xs ys with
  | zero => simp [interleave]
  | succ k ih =>
    cases xs with
    | nil => simp [interleave]
    | cons x xs =>
      cases ys with
      | nil => simp [interleave]
      | cons y ys =>
        rw [interleave]
        split <;> simp only [List.mem_cons, ih] <;> grind

theorem mem_pairUp (s : State) (xs : List Bundle) :
    s ∈ (pairUp xs).flatten ↔ s ∈ xs.flatten := by
  induction xs using pairUp.induct with
  | case1 a b cs ih =>
    simp only [pairUp, List.flatten_cons, List.mem_append, mem_interleave, ih, or_assoc]
  | case2 xs h => rw [pairUp] <;> assumption

theorem mem_rounds (s : State) (k : Nat) (xs : List Bundle) :
    s ∈ rounds k xs ↔ s ∈ xs.flatten := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => rw [rounds, ih, mem_pairUp]

theorem mem_sorted (s : State) (xs : Bundle) : s ∈ sorted xs ↔ s ∈ xs := by
  rw [sorted, mem_rounds]
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,hs⟩
    simp only [List.mem_singleton] at hs
    exact hs.symm ▸ hu
  · intro hs
    exact ⟨[s],⟨s,hs,rfl⟩,by simp⟩

theorem mem_squash (s : State) (xs : Bundle) : s ∈ squash xs ↔ s ∈ xs := by
  induction xs with
  | nil => simp [squash]
  | cons x xs ih =>
    rw [squash]
    split
    · rename_i h
      have hx : x ∈ xs := by
        cases xs <;> simp_all
      rw [ih, List.mem_cons]
      grind
    · simp only [List.mem_cons, ih]

theorem mem_letter (s : State) (J : Nat) (xs : Bundle) (b : Bool) :
    s ∈ letter J xs b ↔ s ∈ columnStep (constants (J-1)) (2*b.toNat)
      (columnStep (constants (J-1)) (2*b.toNat) xs) := by
  simp only [letter, mem_squash, mem_sorted]

end Erdos406Runs.Intervals.Paired


