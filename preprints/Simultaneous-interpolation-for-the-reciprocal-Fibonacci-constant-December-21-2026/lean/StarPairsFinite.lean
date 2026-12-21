module

public import StarPairsGrid

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset FibonacciSpacing.Numeric
namespace FibFrame.Gates

theorem starBand_subset (n : ℕ) : starBand n ⊆ band n true := by
  classical
  exact filter_subset _ _

theorem starPairs_star_moment (n k : ℕ) :
    (∑ i ∈ starBand n, radial i^k) = ∑ i ∈ band n true, starMoment k i := by
  classical
  rw [starBand,sum_filter]
  rfl

theorem starPairs_eq (n : ℕ) :
    mixedMin n = 2*(∑ i ∈ band n true, starPairsKernel n (radial i)) -
      ∑ i ∈ starBand n, starPairsKernel n (radial i) := by
  classical
  let F (i j : RootIndex n) := if isStar j then min (radial i) (radial j) else 0
  let K (i j : RootIndex n) := if isStar i then F i j else 0
  have h (i j : RootIndex n) :
      min (radial i) (radial j)-min (maskedRadial i) (maskedRadial j) =
        F i j+F j i-K i j := by
    have hi := (radial_pos i).le
    have hj := (radial_pos j).le
    by_cases h₁ : isStar i <;> by_cases h₂ : isStar j <;>
      simp [F,K,maskedRadial,h₁,h₂,min_comm,hi,hj]
  have hF (i : RootIndex n) :
      (∑ j ∈ band n true, F i j) = starPairsKernel n (radial i) := by
    unfold starPairsKernel starBand
    rw [sum_filter]
  have hK : (∑ i ∈ band n true, ∑ j ∈ band n true, K i j) =
      ∑ i ∈ starBand n, starPairsKernel n (radial i) := by
    unfold starBand
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases hs : isStar i <;> simp [K,hs,hF]
  unfold mixedMin
  simp_rw [← sum_sub_distrib,h,sum_sub_distrib,sum_add_distrib]
  rw [sum_comm (f := fun i j => F j i),hK]
  simp_rw [hF]
  ring

def starPairsMain (n : ℕ) : ℝ :=
  2*(starGridCount n:ℝ)*(∑ i ∈ band n true, radial i) -
    (1/2:ℝ)*(∑ i ∈ band n true, radial i^2) -
    (starGridCount n:ℝ)*(∑ i ∈ starBand n, radial i) +
    (1/4:ℝ)*(∑ i ∈ starBand n, radial i^2)

def starPairsError (n : ℕ) (s : ℝ) : ℝ :=
  starPairsKernel n s-((starGridCount n:ℝ)*s-s^2/4)

theorem starPairs_error_eq (n : ℕ) :
    mixedMin n - starPairsMain n =
      2*(∑ i ∈ band n true, starPairsError n (radial i)) -
        ∑ i ∈ starBand n, starPairsError n (radial i) := by
  rw [starPairs_eq]
  unfold starPairsMain starPairsError
  simp_rw [sum_sub_distrib,← mul_sum,← sum_div]
  ring

theorem starPairs_error_bound (h : StarWide) (n : ℕ) :
    0 ≤ mixedMin n-starPairsMain n ∧ mixedMin n-starPairsMain n ≤ ((band n true).card:ℝ)/2 := by
  have hE (i : RootIndex n) (hi : i ∈ band n true) :=
    starPairs_kernel_error n (radial i) (radial_pos i).le (starPairs_radial_cap h hi)
  have ha : 0 ≤ ∑ i ∈ band n true, starPairsError n (radial i) :=
    sum_nonneg (fun i hi => (hE i hi).1)
  have hb : 0 ≤ ∑ i ∈ starBand n, starPairsError n (radial i) :=
    sum_nonneg (fun i hi => (hE i (starBand_subset n hi)).1)
  have hc : (∑ i ∈ starBand n, starPairsError n (radial i)) ≤
      ∑ i ∈ band n true, starPairsError n (radial i) :=
    sum_le_sum_of_subset_of_nonneg (starBand_subset n) (fun i hi _ => (hE i hi).1)
  have he : (∑ i ∈ band n true, starPairsError n (radial i)) ≤ ((band n true).card:ℝ)/4 := by
    have hh := sum_le_sum (s := band n true) (fun i hi => (hE i hi).2)
    simpa only [starPairsError,sum_const,nsmul_eq_mul,mul_one_div] using hh
  rw [starPairs_error_eq]
  constructor <;> linarith only [ha,hb,hc,he]

end FibFrame.Gates
