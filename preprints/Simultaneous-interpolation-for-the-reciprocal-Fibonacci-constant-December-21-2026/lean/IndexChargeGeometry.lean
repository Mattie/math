module

public import IndexRootPivot

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
namespace FibFrame

def IndexFamily.posRem (f : IndexFamily) (d : ℕ) (w : ℤ) : ℤ :=
  match f with
  | .firstEven | .firstOdd => 3*w-d
  | .third => 3*w-4*d
  | .fourth => 4*w-5*d
  | .fifth => 4*w-7*d

def IndexFamily.negRem (f : IndexFamily) (d : ℕ) (w : ℤ) : ℤ :=
  match f with
  | .firstEven | .firstOdd => 2*d-4*w
  | .third => 6*d-4*w
  | .fourth => 4*d-3*w
  | .fifth => (2*d-w)/2

def IndexFamily.posCell (f : IndexFamily) (d : ℕ) (w : ℤ) : Gates.Cell :=
  (f.posMode,(f.posRem d w).toNat)

def IndexFamily.negCell (f : IndexFamily) (d : ℕ) (w : ℤ) : Gates.Cell :=
  (f.negMode,(f.negRem d w).toNat)

def IndexFamily.chargeCell (f : IndexFamily) (d : ℕ) (w : ℤ) : Gates.Cell :=
  if 12*w < f.right*d then f.negCell d w else f.posCell d w

def IndexFamily.signOK (f : IndexFamily) (s : Bool) : Prop := f = .fourth → s = true

theorem IndexFamily.posCell_sign (f : IndexFamily) (d : ℕ) (w : ℤ) :
    (f.posCell d w).1.positive = true := by cases f <;> rfl

theorem IndexFamily.negCell_sign (f : IndexFamily) (d : ℕ) (w : ℤ) :
    (f.negCell d w).1.positive = false := by cases f <;> rfl

theorem IndexFamily.posRem_pos (f : IndexFamily) (d : ℕ) (w : ℤ) (h : f.left*d < 12*w) :
    0 < f.posRem d w := by
  cases f <;> simp only [IndexFamily.left,IndexFamily.posRem] at * <;> omega

theorem IndexFamily.negRem_pos (f : IndexFamily) (d : ℕ) (w : ℤ)
    (h : 12*w < f.right*d) (hw : f.parity w) : 0 < f.negRem d w := by
  cases f <;> simp only [IndexFamily.right,IndexFamily.negRem,IndexFamily.parity] at * <;> omega

theorem IndexFamily.posCell_allowed (f : IndexFamily) (d : ℕ) (w : ℤ)
    (h : f.left*d < 12*w) : Gates.allowed (f.posCell d w).1 (f.posCell d w).2 := by
  have hr := f.posRem_pos d w h
  cases f <;> simp only [IndexFamily.posCell,IndexFamily.posMode,Gates.allowed,and_true]
    <;> omega

theorem IndexFamily.negCell_allowed (f : IndexFamily) (d : ℕ) (w : ℤ)
    (h : 12*w < f.right*d) (hw : f.parity w) : Gates.allowed (f.negCell d w).1 (f.negCell d w).2 := by
  have hr := f.negRem_pos d w h hw
  cases f <;> simp only [IndexFamily.negCell,IndexFamily.negMode,Gates.allowed,and_true,
    IndexFamily.negRem,IndexFamily.parity] at * <;> omega

def IndexFamily.atLayer (f : IndexFamily) (k : ℕ) (l : ℤ) : Prop :=
  match f with
  | .firstEven | .firstOdd => (k=6 ∧ l=1) ∨ (k=8 ∧ l=2)
  | .third => (k=6 ∧ l=4) ∨ (k=8 ∧ l=6)
  | .fourth => (k=8 ∧ l=5) ∨ (k=6 ∧ l=4)
  | .fifth => (k=8 ∧ (l=7 ∨ l=8)) ∨ (k=6 ∧ l=6) ∨ (k=2 ∧ l=2) ∨ (k=1 ∧ l=1)

theorem index_band_integer {d : ℤ} {a b v : ℤ} (h : 400 < d)
    (h₁ : a*d-400 ≤ v*d) (h₂ : v*d ≤ b*d+400) : a ≤ v ∧ v ≤ b := by
  constructor
  · by_contra! hn
    have hh := mul_le_mul_of_nonneg_right (show v+1 ≤ a by omega) (show 0 ≤ d by omega)
    nlinarith
  · by_contra! hn
    have hh := mul_le_mul_of_nonneg_right (show b+1 ≤ v by omega) (show 0 ≤ d by omega)
    nlinarith

theorem IndexFamily.band_slot (f : IndexFamily) {k : ℕ} (hk : k=1 ∨ k=2 ∨ k=6 ∨ k=8)
    (d : ℕ) (l : ℤ) (hd : 400 < d)
    (h₁ : f.left*d-400 ≤ ((24/k:ℕ):ℤ)*l*d)
    (h₂ : ((24/k:ℕ):ℤ)*l*d ≤ f.right*d+400) : f.atLayer k l := by
  obtain ⟨hl,hu⟩ := index_band_integer (by omega : 400 < (d:ℤ)) h₁ h₂
  rcases hk with rfl|rfl|rfl|rfl <;> cases f <;>
    norm_num [IndexFamily.atLayer,IndexFamily.left,IndexFamily.right] at hl hu ⊢ <;> omega

namespace Gates

def indexGateCenter (m : Mode) (r : ℕ) (w : ℤ) : ℤ :=
  if m.positive then 12*w-((24/m.slope:ℕ):ℤ)*r else 12*w+((24/m.slope:ℕ):ℤ)*r

theorem indexGateCenter_eq (m : Mode) (r d : ℕ) (w l : ℤ)
    (h : indexGateNumerator m r w = 2*(d:ℤ)*l) :
    indexGateCenter m r w = ((24/m.slope:ℕ):ℤ)*l*d := by
  cases m <;>
    norm_num [indexGateCenter,indexGateNumerator,Mode.positive,Mode.slope] at h ⊢ <;>
    apply mul_left_cancel₀ (a := (2:ℤ)) (by decide)
  case eightPos => linear_combination 3*h
  case sixPos => linear_combination 4*h
  case eightNeg => linear_combination 3*h
  case sixNeg => linear_combination 4*h
  case onePos => linear_combination 24*h
  case oneNeg => linear_combination 24*h
  case twoPos => linear_combination 12*h
  case sixOther => linear_combination 4*h
end Gates
end FibFrame
