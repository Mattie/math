module

public import IndexTwiceCredit

@[expose] public section

/- Two half-integral windows. The earlier pair is shifted by half a
rank with the target, so the widths and the estimates are identical. -/
set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates

def oddFamily (upper : Bool) : IndexFamily := if upper then .third else .firstOdd
def oddBase (upper : Bool) : ℤ := if upper then 8 else -4
def oddLo (upper : Bool) (n d : ℕ) : ℝ :=
  ((oddBase upper:ℝ)+10)*d/12 - 2*(Numeric.c:ℝ)*n + 2
def oddHi (upper : Bool) (d : ℕ) : ℝ := ((oddBase upper:ℝ)+1)*d/12 - 2

def oddGuard (upper : Bool) (d : ℕ) (w : ℤ) : Prop :=
  12*w+24 ≤ oddBase upper*d ∨ oddBase upper*d+24 ≤ 12*w

instance (upper : Bool) (d : ℕ) (w : ℤ) : Decidable (oddGuard upper d w) := by
  unfold oddGuard
  infer_instance

def oddRaw (upper : Bool) (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(oddLo upper n d-1)/2⌉ ⌊(oddHi upper d-1)/2⌋

def oddSlots (upper : Bool) (n d : ℕ) : Finset ℤ :=
  (oddRaw upper n d).filter (fun t => oddGuard upper d (2*t+1))

variable {n d : ℕ} {upper : Bool} {t : ℤ}

theorem oddSlotBounds (ht : t ∈ oddSlots upper n d) :
    oddLo upper n d ≤ 2*(t:ℝ)+1 ∧ 2*(t:ℝ)+1 ≤ oddHi upper d ∧ oddGuard upper d (2*t+1) := by
  obtain ⟨hs,hg⟩ := Finset.mem_filter.mp ht
  rw [oddRaw,Finset.mem_Icc,Int.ceil_le,Int.le_floor] at hs
  exact ⟨by linarith only [hs.1],by linarith only [hs.2],hg⟩

theorem oddSlotRoom (ht : t ∈ oddSlots upper n d) :
    12*(2*t+1)+24 ≤ (oddBase upper+1)*d ∧
      ((2*t+1:ℤ):ℝ) ≤ (oddBase upper:ℝ)*d/12+2*(Mode.sixPos.cutoff:ℝ)*n := by
  obtain ⟨hl,hh,_⟩ := oddSlotBounds ht
  unfold oddLo at hl
  unfold oddHi at hh
  have hc : (Numeric.c:ℝ) ≤ 9*(Numeric.b:ℝ) := by norm_num [Numeric.c,Numeric.b]
  have hcn := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) n)
  constructor
  · have he : 12*(2*(t:ℝ)+1)+24 ≤ ((oddBase upper:ℝ)+1)*d := by linarith only [hh]
    exact_mod_cast he
  · rw [show Mode.sixPos.cutoff = Numeric.b from rfl]
    push_cast
    linarith only [hl,hh,hcn]

theorem oddLabel (upper : Bool) (t : ℤ) : (oddFamily upper).label t = 2*t+1 := by
  cases upper <;> simp [oddFamily,IndexFamily.label,IndexFamily.period,IndexFamily.phase]

theorem oddSlotEarlier (hd : 400 < d) (ht : t ∈ oddSlots upper n d) :
    t ∈ (oddFamily upper).slots n d ∧ 12*(2*t+1)+24 ≤ (oddFamily upper).right*d := by
  obtain ⟨hl,hh,hg⟩ := oddSlotBounds ht
  have hroom := (oddSlotRoom ht).1
  have hs : 12*(2*t+1)+24 ≤ (oddFamily upper).left*d ∧
      12*(2*t+1)+24 ≤ (oddFamily upper).right*d := by
    cases upper <;> norm_num [oddBase,oddFamily,IndexFamily.left,IndexFamily.right] at hroom ⊢ <;> omega
  refine ⟨IndexFamily.mem_slots.mpr ?_,hs.2⟩
  rw [oddLabel]
  refine ⟨?_,?_,Or.inl hs.1,Or.inl hs.2⟩
  · unfold oddLo at hl
    cases upper <;> norm_num [oddBase,oddFamily,IndexFamily.windowLo,IndexFamily.right,
      IndexFamily.negMode,Mode.cutoff] at hl ⊢ <;> linarith
  · have hbp : 0 ≤ 2*(Numeric.b:ℝ)*(n:ℝ) := by
      have : 0 ≤ (Numeric.b:ℝ) := by norm_num [Numeric.b]
      positivity
    have hleft : 12*(2*(t:ℝ)+1)+24 ≤ ((oddFamily upper).left:ℝ)*d := by exact_mod_cast hs.1
    unfold IndexFamily.windowHi
    rw [show (oddFamily upper).posMode.cutoff = Numeric.b by cases upper <;> rfl]
    push_cast
    linarith only [hleft,hbp]

theorem oddSlotCell (hd : 400 < d) (ht : t ∈ oddSlots upper n d) :
    (oddFamily upper).negCell d (2*t+1) ∈ cells n := by
  obtain ⟨hs,he⟩ := oddSlotEarlier hd ht
  have hc := indexChargeCell_mem (oddFamily upper) (show 0<d by omega) hs
  rw [oddLabel,IndexFamily.chargeCell,ite_eq_left (by omega)] at hc
  exact hc

end FibFrame.Gates
