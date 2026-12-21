module

public import ExpandedDet

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

open Matrix
theorem parallel_rows {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.det ≠ 0) {i k : α} {a b : ℂ} {v : α → ℂ}
    (hi : ∀ j, A i j = a * v j) (hk : ∀ j, A k j = b * v j) : i=k := by
  by_contra hn
  have ha : a ≠ 0 := by
    intro h
    exact hA (det_eq_zero_of_row_eq_zero i fun j => by rw [hi,h,zero_mul])
  have h := A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA)
  have h₁ : (A*A⁻¹) i k = 0 := by rw [h,Matrix.one_apply_ne hn]
  have h₂ : (A*A⁻¹) k k = 1 := by rw [h,Matrix.one_apply_eq]
  simp only [Matrix.mul_apply,hi,hk,mul_assoc,← mul_sum] at h₁ h₂
  rw [((mul_eq_zero.mp h₁).resolve_left ha),mul_zero] at h₂
  exact zero_ne_one h₂

variable {e : Expansion n} {p : Pick n} {t : Row n → Choice}
def Shares (e : Expansion n) (t : Row n → Choice) (i : Row n) (R : Col n → ℂ) : Prop :=
  ∃ a : ℂ, ∀ q, pieceEntry e i (t i) q = a * R q

theorem shared_unique (h : (choiceMatrix e p t).det ≠ 0) {i k : Row n} {R : Col n → ℂ}
    (hi : Shares e t i R) (hk : Shares e t k R) : i=k := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hk
  exact parallel_rows (v:=fun j => R (p j)) (a:=a) (b:=b) h
    (fun j => ha (p j)) (fun j => hb (p j))

def commonPositive (n : ℕ) (Q : Bool) (a : ℕ) (q : Col n) : ℂ :=
  if Q then bEntry a (side q) (topDeg n - exponent q)
    else cEntry (jetLength n+a) (side q) (topDeg n - exponent q)
def commonNegative (n : ℕ) (a : ℕ) (q : Col n) : ℂ :=
  divergentEntry a (side q) (exponent q)

abbrev gateRowIndex (i : RootIndex n) : Row n := .inl (.inl i)
abbrev sampleRowIndex (i : Grid n) : Row n := .inl (.inr i)
abbrev minusRowIndex (i : Taylor n) : Row n := .inr (.inl i)
abbrev plusRowIndex (i : Taylor n) : Row n := .inr (.inr i)

theorem shared_pos (e : Expansion n) (t : Row n → Choice) {i : RootIndex n} (hi : i ∈ band n true)
    (ht : (assigned t).d i < jetLength n) :
    Shares e t (gateRowIndex i) (commonPositive n (gateKind i) ((assigned t).d i)) := by
  have hp := (mem_filter.mp hi).2
  refine ⟨(e.gate i).coeff ((assigned t).d i),fun q => ?_⟩
  change (t (.inl (.inl i))).2 < jetLength n at ht
  rw [gateRowIndex,pieceEntry,ite_eq_left hp,Piece.term,ite_eq_right ht.ne]
  rfl

theorem shared_sample (e : Expansion n) (t : Row n → Choice) {i : Grid n}
    (ht : (assigned t).a i < jetLength n) :
    Shares e t (sampleRowIndex i) (commonPositive n ((assigned t).Q i) ((assigned t).a i)) := by
  refine ⟨(e.sample i ((assigned t).Q i)).coeff ((assigned t).a i),fun q => ?_⟩
  change (t (.inl (.inr i))).2 < jetLength n at ht
  rw [sampleRowIndex,pieceEntry,Piece.term,ite_eq_right ht.ne]
  rfl

theorem shared_neg (e : Expansion n) (t : Row n → Choice) {i : RootIndex n} (hi : i ∈ band n false)
    (ht : (assigned t).d i < negCap n (radialFloor i)) :
    Shares e t (gateRowIndex i) (commonNegative n ((assigned t).d i)) := by
  have hp := (mem_filter.mp hi).2
  refine ⟨coordPoint i ^ (assigned t).d i * (divergentGate i).1,fun q => ?_⟩
  change (t (.inl (.inl i))).2 < negCap n (radialFloor i) at ht
  rw [gateRowIndex,pieceEntry,hp,ite_eq_right (by decide),negChoice,ite_eq_right ht.ne]
  rfl

theorem shared_minus (e : Expansion n) (t : Row n → Choice) (i : Taylor n) :
    Shares e t (minusRowIndex i) (commonNegative n i.val) := by
  refine ⟨1,fun q => ?_⟩
  rw [one_mul]
  rfl

theorem gate_choice_le (h : t ∈ Fintype.piFinset (options n)) (i : RootIndex n) :
    (assigned t).d i ≤ gateCap i := by
  have hi := Fintype.mem_piFinset.mp h (gateRowIndex i)
  rw [gateRowIndex,options,mem_product] at hi
  exact Nat.le_of_lt_succ (mem_range.mp hi.2)

theorem valid_of_nonzero (h : t ∈ Fintype.piFinset (options n)) (hd : (choiceMatrix e p t).det ≠ 0) :
    Valid (assigned t) := by
  constructor
  · intro i hi
    simpa only [gateCap,(mem_filter.mp hi).2,ite_true] using gate_choice_le h i
  · intro i hi k hk hKind ht he
    have h₁ := shared_pos e t hi ht
    rw [hKind,he] at h₁
    rw [he] at ht
    exact Sum.inl.inj (Sum.inl.inj (shared_unique hd h₁ (shared_pos e t hk ht)))
  · intro i
    have hi := Fintype.mem_piFinset.mp h (sampleRowIndex i)
    rw [sampleRowIndex,options,mem_product] at hi
    exact Nat.le_of_lt_succ (mem_range.mp hi.2)
  · intro i k hq ht he
    have h₁ := shared_sample e t ht
    rw [hq,he] at h₁
    rw [he] at ht
    exact Sum.inr.inj (Sum.inl.inj (shared_unique hd h₁ (shared_sample e t ht)))
  · intro i hi k hq ht he
    have h₁ := shared_pos e t hi ht
    rw [he] at ht h₁
    have h₂ := shared_sample e t ht
    rw [hq] at h₂
    have hx := Sum.inl.inj (shared_unique hd h₁ h₂)
    cases hx
  · intro i hi ht
    by_contra! hl
    have h₁ := shared_neg e t hi ht
    have hx := shared_unique hd h₁ (shared_minus e t ⟨_,hl⟩)
    cases hx
  · intro i hi k hk he hti htk
    have h₁ := shared_neg e t hi hti
    rw [he] at h₁
    exact Sum.inl.inj (Sum.inl.inj (shared_unique hd h₁ (shared_neg e t hk htk)))

end FibFrame.Gates
