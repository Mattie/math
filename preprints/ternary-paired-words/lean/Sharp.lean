module

public import Classification

@[expose] public section

/-! Sharpness at every admissible length, and the obstruction to a
bounded forbidden-factor description for actual powers. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired
open Erdos406Runs.Witness

private theorem scale {J n : Nat} {c : Int} (ok : Works J n c) :
    Works J (2+n) (9*c) := by
  obtain ⟨u,v,h⟩ := ok
  refine ⟨9*u,9*v,fun j hj => ?_⟩
  have eq : Pattern (9*u) (9*v) (9*c) j = 3^2 * Pattern u v c j := by
    unfold Pattern
    ring
  rw [eq]
  unfold CleanTo
  rw [pow_add, Int.mul_emod_mul_of_pos _ _ (by decide : (0:Int) < 3^2)]
  exact Word.shift (h j hj) 2

private def extend : Nat → List Bool → List Bool
  | 0, w => w
  | k+1, w => false :: extend k w

private theorem extend_properties (k J n : Nat) (w : List Bool)
    (h : Works J n (coefficient w)) (hj : J = 7 ∨ J = 8) :
    (extend k w).length = k + w.length ∧
    Works J (2*k+n) (coefficient (extend k w)) ∧
    (accepts J (extend k w) ↔ accepts J w) := by
  induction k with
  | zero => simpa [extend] using h
  | succ k ih =>
    have eq : advance J (start J) false = start J := by
      rcases hj with rfl | rfl <;> rfl
    rw [extend, List.length_cons, coefficient, show 2*(k+1)+n = 2+(2*k+n) by omega]
    refine ⟨by omega, ?_, ?_⟩
    · simpa using scale ih.2.1
    · unfold accepts
      rw [List.foldl_cons, eq]
      exact ih.2.2

private theorem finite_witness {J n : Nat} (c u v : Int)
    (h : ∀ j : Fin (J+1), ∀ i : Fin n, Erdos406Runs.Witness.bit (Pattern u v c j) i ≤ 1) :
    Works J n c := by
  refine ⟨u,v,fun j hj => clean_at ?_⟩
  intro i hi
  exact h ⟨j,by omega⟩ ⟨i,hi⟩

set_option maxRecDepth 4096 in
private theorem shortEight : Works 7 13 (coefficient [true,true]) :=
  finite_witness _ 9558 (-779) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem shortNine : Works 8 19 (coefficient [true,false,true,true]) :=
  finite_witness _ 7164639 (-196529) (by decide +kernel)

/-- Removing one column from the eight-row threshold changes the answer
at every word length at least two. -/
theorem sharpEight (m : Nat) (hm : 2 ≤ m) :
    ∃ w : List Bool, w.length = m ∧ Occurs 7 (2*m+9) (coefficient w) ∧
      ¬ Occurs 7 (2*m+10) (coefficient w) := by
  obtain ⟨len,ok,test⟩ := extend_properties (m-2) _ _ _ shortEight (.inl rfl)
  simp only [List.length_cons, List.length_nil] at len
  refine ⟨extend (m-2) [true,true], len.trans (by omega), sufficient (by omega) ?_, ?_⟩
  · rwa [show 2*m+9 = 2*(m-2)+13 by omega]
  · rw [eight _ (by omega), ← avoidance7, test]
    exact fun h => Bool.false_ne_true h

/-- Removing one column from the nine-row threshold changes the answer
at every word length at least four. -/
theorem sharpNine (m : Nat) (hm : 4 ≤ m) :
    ∃ w : List Bool, w.length = m ∧ Occurs 8 (2*m+11) (coefficient w) ∧
      ¬ Occurs 8 (2*m+12) (coefficient w) := by
  obtain ⟨len,ok,test⟩ := extend_properties (m-4) _ _ _ shortNine (.inr rfl)
  simp only [List.length_cons, List.length_nil] at len
  refine ⟨extend (m-4) [true,false,true,true], len.trans (by omega), sufficient (by omega) ?_, ?_⟩
  · rwa [show 2*m+11 = 2*(m-4)+19 by omega]
  · rw [nine _ (by omega), ← avoidance8, test]
    exact fun h => Bool.false_ne_true h

/-- No family of bounded-length forbidden factors can replace the eight-row rule. -/
theorem unbounded (k : Nat) (F : List Bool → Prop) (bound : ∀ x, F x → x.length ≤ k) :
    ¬ ∀ w : List Bool, Occurs 7 (2*w.length+10) (coefficient w) ↔
      ∀ x, F x → ¬ List.IsInfix x (paddedWord w) := by
  intro h
  apply no_bounded_factors k F bound
  intro w
  rw [avoidance7, ← eight w (n := 2*w.length+10) (by omega)]
  exact h w

end Erdos406Runs.Intervals.Paired
