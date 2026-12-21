module

public import ArchModel

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

open Filter Topology
open FibonacciSpacing.Numeric

theorem reduced_lim :
    Tendsto (fun n : ℕ => reducedCost n / (n:ℝ)^3) atTop (𝓝 archLimit) := by
  have tp : Tendsto (fun n => ((band n true).card:ℝ)/(n:ℝ)) atTop (𝓝 (D:ℝ)) :=
    band_card_lim true
  have tn : Tendsto (fun n => (negCount n:ℝ)/(n:ℝ)) atTop (𝓝 (d:ℝ)) :=
    band_card_lim false
  have lp : Tendsto (fun n => linearMass n true/(n:ℝ)^2) atTop (𝓝 (Wp:ℝ)) :=
    band_linear_lim true
  have ln : Tendsto (fun n => linearMass n false/(n:ℝ)^2) atTop (𝓝 (Wn:ℝ)) :=
    band_linear_lim false
  have sp : Tendsto (fun n => squareMass n true/(n:ℝ)^3) atTop (𝓝 ((pos 3:ℝ)/3)) :=
    band_square_lim true
  have sn : Tendsto (fun n => squareMass n false/(n:ℝ)^3) atTop (𝓝 ((neg 3:ℝ)/3)) :=
    band_square_lim false
  have tm : Tendsto (fun n => (gridCount n:ℝ)/(n:ℝ)) atTop (𝓝 (M:ℝ)) := by
    rw [show (M:ℝ) = gap/2 by norm_num [M,l,r,gap,g,f]]
    exact gridCount_lim
  have lm : Tendsto (fun n => sampleMass n/(n:ℝ)^2) atTop (𝓝 (S:ℝ)) := grid_linear_lim
  have hm := (((((sp.add sn).const_mul (289/4)).add
    (tm.mul_const (targetScale/(ν:ℝ)))).add
      (((jetLength_lim.add tn).pow 3).div_const (12*negK))).sub
      (jetLength_lim.mul ln)).add (tendsto_const_nhds (x:=sortingConstant-overlapConstant))
  have hr := (hm.add ((inputDegree_lim.mul ((lp.add ln).add lm)).div_const 2)).sub
    (((tp.mul lp).add (tn.mul ln)).div_const 2)
  convert hr.congr' ?_ using 2
  · unfold archLimit sortingConstant overlapConstant negK Numeric.U
    push_cast
    ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold reducedCost mainShift topDeg commonCost
    field_simp

end FibFrame.Gates
