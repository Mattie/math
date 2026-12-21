module

public import PadeBounds
public import JetNegativeEntries

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

structure Expansion (n : ℕ) where
  gateFree : RootIndex n → ℕ → ℂ
  sampleFree : Grid n → ℕ → ℂ
  gate : RootIndex n → Piece
  sample : Grid n → Bool → Piece
  mix : Denominators n

structure Realizes (u v : ℤ) (e : Expansion n) : Prop where
  diag : ∀ t, (e.mix t).coeff 0 = 1
  pos : ∀ i ∈ band n true, ∀ (r : Bool) (l : ℕ), l ≤ topDeg n →
    positiveAt i r l = freeRow (jetLength n) (e.gateFree i) r l + (e.gate i).full (jetLength n) (gateKind i) r l
  sample : ∀ i : Grid n, ∀ (r : Bool) (l : ℕ), l ≤ topDeg n →
    flatSample (sampleAt i) u v r l = freeRow (jetLength n) (e.sampleFree i) r l +
      ∑ b : Bool, (e.sample i b).full (jetLength n) b r l

abbrev Choice := Bool × ℕ

def gateCap (i : RootIndex n) :=
  if i.1.val.1.positive then jetLength n else negCap n (radialFloor i)

def options (n : ℕ) : Row n → Finset Choice
  | .inl (.inl i) => {true} ×ˢ range (gateCap i+1)
  | .inl (.inr _) => univ ×ˢ range (jetLength n+1)
  | .inr _ => {(true,0)}

def assigned (t : Row n → Choice) : Assignment n where
  d i := (t (.inl (.inl i))).2
  Q i := (t (.inl (.inr i))).1
  a i := (t (.inl (.inr i))).2

def unspent (e : Expansion n) : FiniteCoord n → ℕ → ℂ
  | .inl i => if i.1.val.1.positive then e.gateFree i else fun _ => 0
  | .inr i => e.sampleFree i

def negChoice (i : RootIndex n) (t : ℕ) (q : Col n) : ℂ :=
  if t = negCap n (radialFloor i) then divergentResidual i (side q) (exponent q)
  else coordPoint i ^ t * (divergentGate i).1 * divergentEntry t (side q) (exponent q)

def pieceEntry (e : Expansion n) : Row n → Choice → Col n → ℂ
  | .inl (.inl i), b, q =>
    if i.1.val.1.positive then (e.gate i).term (jetLength n) (gateKind i) b.2 (side q) (topDeg n-exponent q)
    else negChoice i b.2 q
  | .inl (.inr i), b, q => (e.sample i b.1).term (jetLength n) b.1 b.2 (side q) (topDeg n-exponent q)
  | .inr (.inl t), _, q => divergentEntry t.val (side q) (exponent q)
  | .inr (.inr t), _, q => mixedEntry e.mix t (side q) (topDeg n-exponent q)

def paidRow (e : Expansion n) (i : Row n) (q : Col n) :=
  ∑ a ∈ options n i, pieceEntry e i a q

theorem negative_whole (i : RootIndex n) (hi : i.1.val.1.positive = false) (q : Col n) :
    (∑ t ∈ range (negCap n (radialFloor i)+1), negChoice i t q) =
      flatGate i (side q) (exponent q) := by
  rw [sum_range_succ]
  have he (t : ℕ) (ht : t ∈ range (negCap n (radialFloor i))) :
      negChoice i t q = coordPoint i ^ t * (divergentGate i).1 *
        divergentEntry t (side q) (exponent q) := by
    rw [negChoice,ite_eq_right (mem_range.mp ht).ne]
  rw [sum_congr rfl he,negChoice,ite_eq_left rfl,divergentResidual,add_sub_cancel]
  simp only [flatGate,hi,Bool.false_eq_true,ite_false,component,adjustedGate,
    divergentGate,site,placeMap,coordPoint,plusOrderComplex]

theorem realizes_finite {e : Expansion n} {u v : ℤ} (h : Realizes u v e)
    (i : FiniteCoord n) (q : Col n) :
    cleanEntry n u v (.inl i) q = freeRow (jetLength n) (unspent e i) (side q)
      (topDeg n-exponent q) + paidRow e (.inl i) q := by
  cases i with
  | inl i =>
    rw [cleanEntry,paidRow,options,sum_product,sum_singleton]
    cases hi : i.1.val.1.positive
    · simp only [unspent,hi,ite_false,Bool.false_eq_true,freeRow,zero_mul,sum_const_zero,zero_add,
        pieceEntry,gateCap]
      exact (negative_whole i hi q).symm
    · simp only [unspent,hi,ite_true,pieceEntry,gateCap]
      have hg : flatGate i (side q) (exponent q) = positiveAt i (side q) (topDeg n-exponent q) := by
        rw [flatGate,hi,ite_eq_left rfl,positiveAt]
      rw [hg]
      exact h.pos i (mem_filter.mpr ⟨mem_univ _,hi⟩) _ _ (Nat.sub_le ..)
  | inr i =>
    rw [cleanEntry,paidRow,options,sum_product]
    exact h.sample i _ _ (Nat.sub_le ..)

theorem paid_minus (e : Expansion n) (t : Taylor n) (q : Col n) :
    paidRow e (.inr (.inl t)) q = divergentEntry t.val (side q) (exponent q) := by
  rw [paidRow,options,sum_singleton,pieceEntry]

theorem paid_plus (e : Expansion n) (t : Taylor n) (q : Col n) :
    paidRow e (.inr (.inr t)) q = mixedEntry e.mix t (side q) (topDeg n-exponent q) := by
  rw [paidRow,options,sum_singleton,pieceEntry]

end FibFrame.Gates
