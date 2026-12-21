module

public import DualBoth
public import StarPairsLimit

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciPrimary FibonacciSort
open FibonacciSpacing.Numeric

def starTag {n : ℕ} (i : RootIndex n) : Bool :=
  open Classical in if isStar i then false else true

def starMinLower (n : ℕ) : ℝ :=
  (starGridCount n:ℝ)*(∑ i ∈ starBand n, radial i) - (∑ i ∈ starBand n, radial i^2)/4

theorem starTag_false (n : ℕ) : dualBand (n:=n) starTag false = starBand n := by
  classical
  ext i
  by_cases h : isStar i <;> simp [dualBand,starTag,h,starBand]

theorem starTag_true_min (n : ℕ) :
    dualMin (n:=n) starTag true =
      ∑ i ∈ band n true,∑ k ∈ band n true,min (maskedRadial i) (maskedRadial k) := by
  classical
  unfold dualMin dualBand
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : isStar i
  · have hn (k : RootIndex n) : 0 ≤ maskedRadial k := by
      by_cases hk : isStar k
      · simp [maskedRadial,hk]
      · simpa [maskedRadial,hk] using (radial_pos k).le
    rw [show maskedRadial i = 0 by simp [maskedRadial,hi]]
    simp [starTag,hi,hn]
  · rw [ite_eq_left (by simp [starTag,hi]),sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases hk : isStar k <;> simp [starTag,hi,hk,maskedRadial,(radial_pos i).le]

theorem starMin_lower (h : StarWide) (n : ℕ) :
    starMinLower n ≤ dualMin (n:=n) starTag false := by
  unfold dualMin starMinLower
  rw [starTag_false,mul_sum,sum_div,←sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hs := starPairs_kernel_error n (radial i) (radial_pos i).le
    (starPairs_radial_cap h (starBand_subset _ hi))
  exact sub_nonneg.mp hs.1

theorem starMin_lower_lim :
    Tendsto (fun n : ℕ => starMinLower n/(n:ℝ)^3) atTop (𝓝 ((z:ℝ)^3/12)) := by
  have hS : Tendsto (fun n => (∑ i ∈ starBand n, radial i)/(n:ℝ)^2) atTop (𝓝 ((z:ℝ)^2/4)) := by
    simpa only [← starPairs_star_moment,pow_one] using starLinear_limit
  have hT : Tendsto (fun n => (∑ i ∈ starBand n, radial i^2)/(n:ℝ)^3) atTop
      (𝓝 ((z:ℝ)^3/6)) := by
    convert starMoment_limit (k := 2) (by decide) using 1
    · simp_rw [starPairs_star_moment]
    · norm_num
  have hl := (starPairs_count_limit.mul hS).sub (hT.div_const 4)
  convert hl.congr' ?_ using 2
  · ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold starMinLower
    field_simp

def dualSaving (n : ℕ) : ℝ :=
  (∑ i ∈ band n true,starPrice i) +
    ((jetLength n:ℝ)+(gridCount n:ℝ))*(∑ i ∈ band n true,starMoment 1 i) -
    (mixedMin n-starMinLower n)/2

def dualLimit : ℝ :=
  389/24*(z:ℝ)^3+((j:ℝ)+(M:ℝ))*(z:ℝ)^2/4-
    ((z:ℝ)*(Wp:ℝ)-(FibonacciSpacing.Numeric.pos 3:ℝ)/6-(z:ℝ)^3/6)/2

theorem dualSaving_limit (h : StarWide) :
    Tendsto (fun n : ℕ => dualSaving n / (n:ℝ)^3) atTop (𝓝 dualLimit) := by
  have hg : Tendsto (fun n : ℕ => (gridCount n:ℝ)/(n:ℝ)) atTop (𝓝 (M:ℝ)) := by
    simpa [mesh,div_eq_mul_inv] using count_mesh_lim
  have hl := (starPrice_limit.add ((jetLength_lim.add hg).mul starLinear_limit)).sub
    (((mixedMin_limit h).sub starMin_lower_lim).div_const 2)
  convert hl.congr' ?_ using 2
  · unfold dualLimit
    ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold dualSaving
    field_simp

def dualWeight : ℝ := (Wp:ℝ)-(z:ℝ)^2/2

theorem dualMoment_false (n : ℕ) :
    dualMoment (n:=n) starTag false = ∑ i ∈ band n true,starMoment 1 i := by
  rw [dualMoment,starTag_false,←starPairs_star_moment]
  simp only [pow_one]

theorem dualMoment_limit :
    Tendsto (fun n : ℕ => (dualMoment (n:=n) starTag true - dualMoment (n:=n) starTag false) /
      (n:ℝ)^2) atTop (𝓝 dualWeight) := by
  have hA : Tendsto (fun n => (∑ i ∈ band n true, radial i)/(n:ℝ)^2) atTop (𝓝 (Wp:ℝ)) :=
    band_linear_lim true
  have hl := hA.sub (starLinear_limit.const_mul 2)
  convert hl.congr' ?_ using 2
  · unfold dualWeight
    ring
  · refine Eventually.of_forall fun n => ?_
    have h : dualMoment (n:=n) starTag true + dualMoment (n:=n) starTag false =
        ∑ i ∈ band n true,radial i := bool_partition _ starTag _
    dsimp only
    rw [←h,←dualMoment_false]
    ring

end FibFrame.Gates
