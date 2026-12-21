module

public import CleanEntries
public import LevelDefs

@[expose] public section

/- All terms in the next comparison are measured in base φ.
There is one formula before the row factors, another after cancelling
same-sign resultants. Keeping them separate makes the cancellation exact. -/
set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

open Filter

def minMass (n : ℕ) (pos : Bool) : ℝ :=
  ∑ i ∈ band n pos, ∑ j ∈ band n pos, min (radial i) (radial j)
def linearMass (n : ℕ) (pos : Bool) : ℝ := ∑ i ∈ band n pos, radial i
def squareMass (n : ℕ) (pos : Bool) : ℝ := ∑ i ∈ band n pos, (radial i)^2
def sampleMass (n : ℕ) : ℝ := ∑ i : Grid n, sampleHeight i
def mainShift (n : ℕ) : ℝ :=
  (topDeg n:ℝ)*(linearMass n true + linearMass n false + sampleMass n)

def sortingConstant : ℝ :=
  (Numeric.M:ℝ)*(-(Numeric.E:ℝ)-(Numeric.j:ℝ)+(Numeric.L:ℝ))-(Numeric.T:ℝ)-(Numeric.T₁:ℝ)-(Numeric.starSaving:ℝ)
def overlapConstant : ℝ := (Numeric.h:ℝ)^3 / 1851
def commonCost (n : ℕ) : ℝ :=
  289/4 * (squareMass n true + squareMass n false) +
  (gridCount n:ℝ)*(targetScale/(Numeric.ν:ℝ))*(n:ℝ)^2 +
  ((jetLength n:ℝ) + negCount n)^3/(12*negK) -
  (jetLength n:ℝ) * linearMass n false +
  (sortingConstant-overlapConstant) * (n:ℝ)^3

def baseCost (n : ℕ) : ℝ := commonCost n - (minMass n true + minMass n false)/2
def reducedCost (n : ℕ) : ℝ := commonCost n + mainShift n/2 -
  (((band n true).card:ℝ) * linearMass n true + (negCount n:ℝ) * linearMass n false)/2

def baseGoal : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u v : ℤ, goodTest n u v →
  ∀ p : Pick n, ‖baseDet n u v p‖ ≤ Real.exp (jetPhiLog * (baseCost n + ε * (n:ℝ)^3))

theorem band_sum {n : ℕ} (g : RootIndex n → ℝ) :
    (∑ i, g i) = (∑ i ∈ band n true, g i) + ∑ i ∈ band n false, g i := by
  unfold band
  rw [sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases i.1.val.1.positive <;> simp

theorem familySpread_eq (n : ℕ) (pos : Bool) (K : ℝ) :
    familySpread n pos K =
      2*jetPhiLog*(((band n pos).card:ℝ)*linearMass n pos - minMass n pos)
        - K*((band n pos).card:ℝ)^2 := by
  have hm (x y : ℝ) : |x-y| = x+y-2*min x y := by
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]
      ring
  unfold familySpread linearMass minMass
  simp only [hm,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  ring

theorem exact_cancellation (n : ℕ) (K : ℝ) :
    jetPhiLog*(mainShift n + 2*baseCost n) -
      (familySpread n true K + familySpread n false K)/2 =
    2*jetPhiLog*reducedCost n + K/2*(((band n true).card:ℝ)^2 + (negCount n:ℝ)^2) := by
  rw [familySpread_eq,familySpread_eq,baseCost,reducedCost,negCount]
  ring

end FibFrame.Gates
