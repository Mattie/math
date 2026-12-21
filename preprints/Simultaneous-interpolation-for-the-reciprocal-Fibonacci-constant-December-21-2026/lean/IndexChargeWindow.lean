module

public import IndexSelectedCharge
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame

instance : Fintype IndexFamily where
  elems := {.firstEven,.firstOdd,.third,.fourth,.fifth}
  complete := by intro f; cases f <;> decide

def IndexFamily.period (f : IndexFamily) : ℕ := if f = .fourth then 4 else 2

def IndexFamily.phase (f : IndexFamily) : ℤ :=
  match f with
  | .firstOdd | .third => 1
  | _ => 0

def IndexFamily.label (f : IndexFamily) (t : ℤ) : ℤ := (f.period:ℤ)*t+f.phase

theorem IndexFamily.period_pos (f : IndexFamily) : 0 < f.period := by cases f <;> decide

theorem IndexFamily.label_injective (f : IndexFamily) : Function.Injective f.label := by
  intro t u he
  unfold IndexFamily.label at he
  exact mul_left_cancel₀ (show (f.period:ℤ) ≠ 0 by exact_mod_cast f.period_pos.ne') (add_right_cancel he)

theorem IndexFamily.label_parity (f : IndexFamily) (t : ℤ) : f.parity (f.label t) := by
  cases f <;> simp [IndexFamily.label,IndexFamily.parity,IndexFamily.period,IndexFamily.phase]

def IndexFamily.signs (f : IndexFamily) : Finset Bool :=
  if f = .fourth then {true} else Finset.univ

theorem IndexFamily.signs_ok (f : IndexFamily) {s : Bool} (h : s ∈ f.signs) : f.signOK s := by
  intro hf
  subst f
  simpa [IndexFamily.signs] using h

def IndexFamily.windowLo (f : IndexFamily) (n d : ℕ) : ℝ :=
  (f.right:ℝ)*d/12-2*(f.negMode.cutoff:ℝ)*n

def IndexFamily.windowHi (f : IndexFamily) (n d : ℕ) : ℝ :=
  (f.left:ℝ)*d/12+2*(f.posMode.cutoff:ℝ)*n

def IndexFamily.rawSlots (f : IndexFamily) (n d : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(f.windowLo n d-f.phase)/(f.period:ℝ)⌉
    ⌊(f.windowHi n d-f.phase)/(f.period:ℝ)⌋

def IndexFamily.guard (f : IndexFamily) (d : ℕ) (w : ℤ) : Prop :=
  (12*w+24 ≤ f.left*d ∨ f.left*d+24 ≤ 12*w) ∧
  (12*w+24 ≤ f.right*d ∨ f.right*d+24 ≤ 12*w)

instance (f : IndexFamily) (d : ℕ) (w : ℤ) : Decidable (f.guard d w) := by
  unfold IndexFamily.guard
  infer_instance

def IndexFamily.slots (f : IndexFamily) (n d : ℕ) : Finset ℤ :=
  (f.rawSlots n d).filter (fun t => f.guard d (f.label t))

theorem IndexFamily.mem_rawSlots {f : IndexFamily} {n d : ℕ} {t : ℤ} :
    t ∈ f.rawSlots n d ↔ f.windowLo n d ≤ (f.label t:ℝ) ∧ (f.label t:ℝ) ≤ f.windowHi n d := by
  have hp : 0 < (f.period:ℝ) := by exact_mod_cast f.period_pos
  unfold IndexFamily.rawSlots IndexFamily.label
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ hp,le_div_iff₀ hp]
  push_cast
  rw [mul_comm (t:ℝ)]
  constructor
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩
  · intro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith⟩

theorem IndexFamily.mem_slots {f : IndexFamily} {n d : ℕ} {t : ℤ} :
    t ∈ f.slots n d ↔ f.windowLo n d ≤ (f.label t:ℝ) ∧ (f.label t:ℝ) ≤ f.windowHi n d ∧
      f.guard d (f.label t) := by
  rw [IndexFamily.slots,Finset.mem_filter,IndexFamily.mem_rawSlots,and_assoc]

theorem IndexFamily.left_lt_right (f : IndexFamily) (d : ℕ) (hd : 0 < d) :
    f.left*d < f.right*d := by cases f <;> simp [IndexFamily.left,IndexFamily.right] <;> omega

namespace Gates

private theorem indexSpan_cap (n : ℕ) (b : Cell) (hb : allowed b.1 b.2)
    (h : (indexSpan b:ℝ) ≤ 24*(b.1.cutoff:ℝ)*n) : b ∈ cells n := by
  have hp : 0 < (b.1.slope:ℝ) := by exact_mod_cast (slope_range b.1).1
  have hpr : 0 < (2:ℝ) * b.1.slope := by positivity
  have he : (indexSpan b:ℝ) = 48 * ((b.2:ℝ)/(2*(b.1.slope:ℝ))) := by
    rcases b with ⟨m,r⟩
    cases m <;> norm_num [indexSpan,Mode.slope] <;> ring
  apply mem_cells_real.mpr
  refine ⟨hb,?_⟩
  rw [he] at h
  have hh : (b.2:ℝ)/(2*(b.1.slope:ℝ)) ≤ (b.1.cutoff:ℝ)*n/2 := by
    linarith
  have hh' := (div_le_iff₀ hpr).mp hh
  convert hh' using 1; ring

theorem indexPos_mem_cells (f : IndexFamily) (n d : ℕ) (w : ℤ)
    (hl : f.left*d < 12*w) (hu : (w:ℝ) ≤ f.windowHi n d) : f.posCell d w ∈ cells n := by
  apply indexSpan_cap n _ (f.posCell_allowed d w hl)
  rw [indexSpan_posCell f d w hl]
  push_cast
  unfold IndexFamily.windowHi at hu
  change 12*(w:ℝ)-(f.left:ℝ)*d ≤ 24*(f.posMode.cutoff:ℝ)*n
  linarith

theorem indexNeg_mem_cells (f : IndexFamily) (n d : ℕ) (w : ℤ)
    (hr : 12*w < f.right*d) (hl : f.windowLo n d ≤ (w:ℝ)) (hw : f.parity w) :
    f.negCell d w ∈ cells n := by
  apply indexSpan_cap n _ (f.negCell_allowed d w hr hw)
  rw [indexSpan_negCell f d w hr hw]
  push_cast
  unfold IndexFamily.windowLo at hl
  change (f.right:ℝ)*d-12*(w:ℝ) ≤ 24*(f.negMode.cutoff:ℝ)*n
  linarith

theorem indexChargeCell_mem (f : IndexFamily) {n d : ℕ} (hd : 0 < d) {t : ℤ}
    (ht : t ∈ f.slots n d) : f.chargeCell d (f.label t) ∈ cells n := by
  obtain ⟨hl,hu,hg⟩ := IndexFamily.mem_slots.mp ht
  have hLR := f.left_lt_right d hd
  unfold IndexFamily.chargeCell
  split
  · exact indexNeg_mem_cells f n d _ (by assumption) hl (f.label_parity t)
  · exact indexPos_mem_cells f n d _ (by omega) hu

theorem indexChargeCell_rule {p e d n : ℕ} (f : IndexFamily) (h : IndexRootParameters p e d)
    (P : IndexPivotData) (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (t : ℤ) (s : Bool)
    (ht : t ∈ f.slots n d) (hs : s ∈ f.signs) (i : IndexCellNumber n)
    (hi : indexCells n i = f.chargeCell d (f.label t)) :
    IndexCharged (indexCells n) i p e d (f.label t,s) := by
  obtain ⟨hl,hu,hg⟩ := IndexFamily.mem_slots.mp ht
  have hLR := f.left_lt_right d h.d_pos
  have hw := f.label_parity t
  have hS := f.signs_ok hs
  let w := f.label t
  change indexCells n i = f.chargeCell d w at hi
  change f.guard d w at hg
  unfold IndexFamily.guard at hg
  unfold IndexFamily.chargeCell at hi
  split at hi
  · rename_i hr
    rcases hg.1 with hg'|hg'
    · exact indexSelected_negative_short f h hd w s hw hS hg' hr hi
    · have hjm : f.posCell d w ∈ cells n := indexPos_mem_cells f n d w (by omega) hu
      let j := (indexOrder n).symm ⟨_,hjm⟩
      have hj : indexCells n j = f.posCell d w := congrArg Subtype.val ((indexOrder n).apply_symm_apply _)
      exact indexSelected_negative_middle f h P hp hd w s hw hS hg' (by omega) hi hj
  · exact indexSelected_positive f h P hp hd w s hw hS (by omega) (by omega) hi

end Gates
end FibFrame
