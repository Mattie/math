module

public import Arithmetic
public import Certificate

@[expose] public section

/-! The finite closure implies the statement for every word and every
width above the sharp boundary, including odd terminal widths. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired

theorem tidy_mono {n m : Nat} (h : m ≤ n) {x : Int} (e : tidy n x) : tidy m x := by
  induction m generalizing n x with
  | zero => exact tidy_zero _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [tidy] at e ⊢
      exact ⟨e.1, ih (by omega : m ≤ n) e.2⟩

theorem survives_mono {cs : Coeff} {ss : Bundle} {n m : Nat} {c : Int}
    (h : m ≤ n) (e : survives cs ss n c) : survives cs ss m c := by
  obtain ⟨s,hs,w,v,hw,hv,r⟩ := e
  refine ⟨s,hs,w,v,tidy_mono h hw,tidy_mono h hv,?_⟩
  clear hs
  induction cs generalizing s with
  | nil => cases s <;> simp [rows] at * <;> omega
  | cons ab cs ih =>
    obtain ⟨a,b⟩ := ab
    cases s with
    | nil => simp [rows] at *; omega
    | cons t ts =>
      rw [rows] at r ⊢
      exact ⟨tidy_mono h r.1,ih ts r.2⟩

namespace Verified
variable {J N : Nat} {T : Table} (h : Verified J N T)
include h

theorem edge {i : Nat} (hi : i < N) (b : Bool) :
    jump T i b < N ∧ (T (jump T i b)).q = advance J (T i).q b ∧
    (T (jump T i b)).carrySet = letter J (T i).carrySet b := by
  have g := h.closed i (Nat.zero_le i) hi
  simp only [checkNode, Bool.and_eq_true, checkEdge, decide_eq_true_eq, beq_iff_eq] at g
  cases b <;> grind

theorem tailCheck {i : Nat} (hi : i < N) :
    finish J (T i).q = finish J (T (jump T i false)).q ∧
    finish J (T i).q = (!(T (zeros T i (J-2))).carrySet.isEmpty) := by
  have g := h.closed i (Nat.zero_le i) hi
  simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at g
  exact ⟨g.1.2,g.2⟩

theorem twoZero {i : Nat} (hi : i < N) (n : Nat) :
    survives (constants (J-1)) (T i).carrySet (n+2) 0 ↔
    survives (constants (J-1)) (T (jump T i false)).carrySet n 0 := by
  rw [(h.edge hi false).2.2]
  simpa [coefficient] using nextLetter J (T i).carrySet n false []

theorem stop {i : Nat} (hi : i < N) (l : Nat) :
    survives (constants (J-1)) (T i).carrySet (2*l) 0 ↔
    (T (zeros T i l)).carrySet.isEmpty = false := by
  induction l generalizing i with
  | zero => exact atEnd ..
  | succ l ih =>
    rw [show 2*(l+1) = 2*l+2 by omega, h.twoZero hi, zeros, ih (h.edge hi false).1]

theorem longer {i : Nat} (hi : i < N) (l : Nat) :
    survives (constants (J-1)) (T i).carrySet (2*(J-2)+2*l) 0 ↔ finish J (T i).q = true := by
  induction l generalizing i with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero, h.stop hi, (h.tailCheck hi).2]
    simp
  | succ l ih =>
    rw [show 2*(J-2)+2*(l+1) = 2*(J-2)+2*l+2 by omega, h.twoZero hi,
      ih (h.edge hi false).1, (h.tailCheck hi).1]

theorem read {i : Nat} (hi : i < N) (w : List Bool) {n : Nat}
    (hn : 2*w.length+2*(J-2) ≤ n) :
    survives (constants (J-1)) (T i).carrySet n (coefficient w) ↔
    finish J (w.foldl (advance J) (T i).q) = true := by
  induction w generalizing i n with
  | nil =>
    simp only [List.foldl_nil, coefficient]
    simp only [List.length_nil] at hn
    exact ⟨fun e => (h.longer hi 0).mp (survives_mono (by omega) e),
      fun e => survives_mono (by omega) ((h.longer hi n).mpr e)⟩
  | cons b w ih =>
    simp only [List.length_cons] at hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    rw [nextLetter, List.foldl_cons, ← (h.edge hi b).2.2, ← (h.edge hi b).2.1]
    exact ih (h.edge hi b).1 (by omega)

theorem result (w : List Bool) {n : Nat} (hn : 2*w.length+2*(J-2) ≤ n) :
    survives (constants (J-1)) (init J) n (coefficient w) ↔ accepts J w := by
  rw [accepts, ← h.initial, ← h.beginAt]
  exact h.read h.pos w hn

end Verified
end Erdos406Runs.Intervals.Paired

