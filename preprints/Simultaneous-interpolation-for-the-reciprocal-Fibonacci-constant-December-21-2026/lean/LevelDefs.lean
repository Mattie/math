module

public import RadiusCount

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset
open FibonacciSpacing.Numeric

def radialFloor {n : ℕ} (i : RootIndex n) : ℕ := ⌊radial i⌋₊
def negCount (n : ℕ) : ℕ := (band n false).card
def negK : ℝ := 389/2+30

def bLevel (n y : ℕ) : ℝ := max 0 (((jetLength n:ℝ)+negCount n-negK*y)/2)
def iLevel (n y : ℕ) : ℝ := bLevel n y + (389/2:ℝ)*y

def tax (n j : ℕ) : ℝ := ∑ y ∈ range n, max 0 (bLevel n y - (j:ℝ))
def fee (n t : ℕ) : ℝ := ∑ y ∈ range n, max 0 ((t:ℝ) - iLevel n y)
def highGain (n v j : ℕ) : ℝ := ∑ y ∈ range v, max 0 ((j:ℝ)-bLevel n 0-(389/2:ℝ)*y)
def loss (n v t : ℕ) : ℝ := ∑ y ∈ range v, min (t:ℝ) (iLevel n y)
def negCap (n v : ℕ) : ℕ := ⌈iLevel n v⌉₊
def hiStart (n : ℕ) : ℕ := ⌈bLevel n 0⌉₊

theorem bLevel_nonneg (n y : ℕ) : 0 ≤ bLevel n y := le_max_left _ _
theorem iLevel_nonneg (n y : ℕ) : 0 ≤ iLevel n y :=
  add_nonneg (bLevel_nonneg n y) (by positivity)

theorem radialFloor_le {n : ℕ} (i : RootIndex n) : radialFloor i ≤ n :=
  Nat.floor_le_of_le (radial_le_n i)

theorem radialFloor_mem {n : ℕ} (i : RootIndex n) :
    (radialFloor i:ℝ) ≤ radial i ∧ radial i < (radialFloor i:ℝ)+1 :=
  ⟨Nat.floor_le (radial_pos i).le,Nat.lt_floor_add_one _⟩

theorem iLevel_mono (n : ℕ) : Monotone (iLevel n) := by
  intro u v huv
  have hv : (u:ℝ) ≤ v := by exact_mod_cast huv
  unfold iLevel bLevel negK
  simp only [← max_add_add_right,zero_add]
  apply max_le_max
  · linarith
  · linarith

end FibFrame.Gates
