module

public import LevelPositiveRank
public import Radius

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology Function FibonacciPrimary FibonacciSort
open FibonacciSpacing.Numeric

def sampleWeight (n : ℕ) (i : Fin (gridCount n)) : ℝ :=
  ((2*(gridStart n+(i:ℕ)):ℕ):ℝ)

theorem sampleWeight_nonneg (n : ℕ) (i : Fin (gridCount n)) : 0 ≤ sampleWeight n i :=
  Nat.cast_nonneg _

theorem radial_lt_sample {n : ℕ} (i : RootIndex n) (k : Fin (gridCount n)) :
    radial i < sampleWeight n k := by
  have h := below_sample i.1.property (k:ℕ)
  have hr : (i.1.val.2:ℝ) < sampleWeight n k*(i.1.val.1.slope:ℝ) := by
    unfold sampleWeight
    exact_mod_cast h
  exact (div_lt_iff₀ (by exact_mod_cast (slope_range i.1.val.1).1 :
    (0:ℝ) < i.1.val.1.slope)).mpr hr

theorem rawSampleScore_change (n : ℕ) (k : Fin (gridCount n)) (q : Bool) (a b : ℕ) :
    rawSampleScore n k q a-rawSampleScore n k q b = ((b:ℝ)-(a:ℝ))*sampleWeight n k := by
  unfold rawSampleScore sampleWeight
  ring

end FibFrame.Gates
