module

public import SampleSplitReceipt
public import SampleSplitCombined
public import PrimaryAverage
public import MinorPair

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciPrimary Finset Filter FibonacciSpacing
namespace FibFrame.Gates
open Packed

def multiple (r : ℕ) := (Algebra.lmul ℤ O (r:O)).toAddMonoidHom.range

theorem multiple_index {r : ℕ} (hr : 0 < r) : (multiple r).index = r^2 := by
  have hn : (r:O) ≠ 0 := by exact_mod_cast hr.ne'
  have hi : Function.Injective (Algebra.lmul ℤ O (r:O)) := by
    intro x y h
    exact mul_left_cancel₀ hn h
  rw [multiple,index_range_lmul _ hi]
  apply Nat.cast_injective (R:=ℝ)
  rw [norm_abs_pair,map_natCast,map_natCast,map_natCast,Nat.cast_pow,
    abs_of_nonneg (Nat.cast_nonneg _),pow_two]

theorem index_across_samples {ι : Type} [Fintype ι] (d : ι → ℕ)
    (hd : ∀ i, 0 < d i) (L : AddSubgroup (ι → O))
    (hl : ∀ x ∈ L, ∀ i, (d i:O) ∣ x i) : (∏ i, d i)^2 ∣ L.index := by
  have h : L ≤ AddSubgroup.pi Set.univ (fun i => multiple (d i)) := by
    intro x hx i _
    obtain ⟨y,hy⟩ := hl x hx i
    exact ⟨y,hy.symm⟩
  have hi := AddSubgroup.index_dvd_of_le h
  rw [AddSubgroup.index_pi] at hi
  simpa only [multiple_index (hd _),prod_pow] using hi

def testDiv (n : ℕ) (j : Fin (gridCount n)) := FibonacciSample.combinedSampleFactor n (gridPoint n j.val)
def testCredit (n : ℕ) := (∏ j : Fin (gridCount n), testDiv n j)^2

theorem testDiv_pos (n : ℕ) (j : Fin (gridCount n)) : 0 < testDiv n j :=
  FibonacciSample.combinedSampleFactor_pos _ _

theorem testCredit_pos (n : ℕ) : 0 < testCredit n :=
  pow_pos (prod_pos (fun j _ => testDiv_pos n j)) _

open scoped goldenRatio in
theorem testCredit_log (n : ℕ) :
    Real.log (testCredit n : ℝ) / (2*(n:ℝ)^3 * Real.log φ) = FibonacciSample.combinedSampleMass n := by
  have hd : ∀ j ∈ univ, (testDiv n j:ℝ) ≠ 0 :=
    fun j _ => by exact_mod_cast (testDiv_pos n j).ne'
  rw [testCredit,Nat.cast_pow,Nat.cast_prod,Real.log_pow,Real.log_prod hd]
  unfold FibonacciSample.combinedSampleMass gridMean MeasureScout.lg
  push_cast
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [testDiv,← sum_div]
  ring

open scoped goldenRatio in
theorem testCredit_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (Numeric.M:ℝ)*(Numeric.massIncl)-ε ≤
      Real.log (testCredit n : ℝ) / (2*(n:ℝ)^3 * Real.log φ) := by
  have hB : (Numeric.massIncl:ℝ) ≤ (Numeric.mass:ℝ)+(FibonacciSample.splitMass:ℝ) := by
    rw [Numeric.massIncl,FibonacciSample.split_mass_lock]
    push_cast
    exact le_rfl
  simpa only [testCredit_log] using FibonacciSample.combined_average_lower verified_average_lower hB he

end FibFrame.Gates
