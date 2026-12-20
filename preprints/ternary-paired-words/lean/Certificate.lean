module

public import Carry
public import Language

@[expose] public section

/-! Local obligations for an all-length certificate. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired

structure Node where
  carrySet : Bundle
  q : Nat
  lo : Nat
  hi : Nat

abbrev Table := Nat → Node

def jump (T : Table) (i : Nat) (b : Bool) : Nat :=
  if b then (T i).hi else (T i).lo

def zeros (T : Table) (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => zeros T (jump T i false) n

def checkEdge (J N : Nat) (T : Table) (i : Nat) (b : Bool) : Bool :=
  let j := jump T i b
  decide (j < N) &&
    ((T j).q == advance J (T i).q b) &&
    ((T j).carrySet == letter J (T i).carrySet b)

def checkNode (J N : Nat) (T : Table) (i : Nat) : Bool :=
  checkEdge J N T i false && checkEdge J N T i true &&
    (finish J (T i).q == finish J (T (jump T i false)).q) &&
    (finish J (T i).q == !(T (zeros T i (J-2))).carrySet.isEmpty)

def Checked (J N : Nat) (T : Table) (lo hi : Nat) :=
  ∀ i, lo ≤ i → i < hi → checkNode J N T i = true

theorem checked_part {J N lo hi : Nat} {T : Table}
    (h : ((List.range' lo (hi-lo)).all (checkNode J N T)) = true) :
    Checked J N T lo hi := by
  intro i a b
  exact List.all_eq_true.mp h i (by rw [List.mem_range']; exact ⟨i-lo,by omega,by omega⟩)

theorem checked_join {J N lo mid hi : Nat} {T : Table}
    (h : Checked J N T lo mid) (g : Checked J N T mid hi) : Checked J N T lo hi := by
  intro i a b
  by_cases c : i < mid
  · exact h i a c
  · exact g i (by omega) b

structure Verified (J N : Nat) (T : Table) : Prop where
  pos : 0 < N
  initial : (T 0).carrySet = init J
  beginAt : (T 0).q = start J
  closed : Checked J N T 0 N

end Erdos406Runs.Intervals.Paired


