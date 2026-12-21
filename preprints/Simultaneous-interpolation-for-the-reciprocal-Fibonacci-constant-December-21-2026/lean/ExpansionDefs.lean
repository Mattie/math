module

public import ArchModel
public import SortSample

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

open Filter FibonacciSort

def positiveAt (i : RootIndex n) (r : Bool) (l : ℕ) :=
  (coordPoint i)⁻¹^l * component r (adjustedGate false i.1.val i.2)

def bEntry (t : ℕ) (r : Bool) (l : ℕ) : ℂ :=
  if r then (if t = l then 1 else 0) else 0

def cEntry (t : ℕ) (r : Bool) (l : ℕ) : ℂ := flatJet plusJet t r l

def freeRow (J : ℕ) (c : ℕ → ℂ) (r : Bool) (l : ℕ) : ℂ :=
  ∑ t ∈ range J, c t * cEntry t r l

structure Piece where
  coeff : ℕ → ℂ
  remainder : Bool → ℕ → ℂ

def Piece.term (P : Piece) (J : ℕ) (Q : Bool) (a : ℕ) (r : Bool) (l : ℕ) : ℂ :=
  if a = J then P.remainder r l else
    P.coeff a * (if Q then bEntry a r l else cEntry (J+a) r l)

def Piece.full (P : Piece) (J : ℕ) (Q : Bool) (r : Bool) (l : ℕ) : ℂ :=
  ∑ a ∈ range (J+1), P.term J Q a r l

def gateCost (i : RootIndex n) (a : ℕ) : ℝ := 289*(radial i)^2/4 - (a:ℝ)*radial i
def sampleCost (i : Grid n) (Q : Bool) (a : ℕ) : ℝ :=
  (targetScale/(Numeric.ν:ℝ))*(n:ℝ)^2 + rawSampleScore n i Q a

def PositiveData (ε : ℝ) (i : RootIndex n) (c : ℕ → ℂ) (P : Piece) : Prop :=
  (∀ (r : Bool) (l : ℕ), l ≤ topDeg n →
    positiveAt i r l = freeRow (jetLength n) c r l + P.full (jetLength n) true r l) ∧
  (∀ (r : Bool) (l : ℕ), l ≤ topDeg n → ∀ a ≤ jetLength n,
    ‖P.term (jetLength n) true a r l‖ ≤
      Real.exp (jetPhiLog * (ε*(n:ℝ)^2 + gateCost i a)))

def SampleData (ε : ℝ) (u v : ℤ) (i : Grid n) (c : ℕ → ℂ) (P : Bool → Piece) : Prop :=
  (∀ (r : Bool) (l : ℕ), l ≤ topDeg n →
    flatSample (sampleAt i) u v r l = freeRow (jetLength n) c r l +
      ∑ Q : Bool, (P Q).full (jetLength n) Q r l) ∧
  (∀ (r : Bool) (l : ℕ), l ≤ topDeg n → ∀ Q : Bool, ∀ a ≤ jetLength n,
    ‖(P Q).term (jetLength n) Q a r l‖ ≤
      Real.exp (jetPhiLog * (ε*(n:ℝ)^2 + sampleCost i Q a)))

def positiveGoal : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∀ i ∈ band n true, ∃ c P, PositiveData ε i c P
def sampleGoal : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∀ u v : ℤ, goodTest n u v → ∀ i : Grid n, ∃ c P, SampleData ε u v i c P
end FibFrame.Gates
