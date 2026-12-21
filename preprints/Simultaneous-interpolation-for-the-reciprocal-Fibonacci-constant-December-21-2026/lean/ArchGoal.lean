module

public import ArchLimit
public import ArchComparison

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

theorem cost_limit (K δ : ℝ) : Tendsto
    (fun n : ℕ => (2*jetPhiLog*(reducedCost n + δ*(n:ℝ)^3) + errorCoeff K*(n:ℝ)^2) /
      (2*(n:ℝ)^3*jetPhiLog)) atTop (𝓝 (archLimit+δ)) := by
  have hs := ((tendsto_const_nhds (x:=errorCoeff K/(2*jetPhiLog))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hh := (reduced_lim.add (tendsto_const_nhds (x:=δ))).add hs
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hk := jetPhiLog_pos
  field_simp

theorem arch_of_base (hd : baseGoal) : archGoal := by
  intro ε hε
  obtain ⟨K,hK,hs⟩ := exists_separated
  have hε' : 0 < ε/2 := half_pos hε
  have ht := (cost_limit K (ε/2)).eventually (gt_mem_nhds (by linarith :
    archLimit+ε/2 < archLimit+ε))
  filter_upwards [ht,hd _ hε',counts_all] with n hc hb hn u v hv p hp _
  have hl := compare_one_pair hK.le hs hn.1 hn.2.2.2.1 u v p hp _ (hb u v hv)
  have hk : 0 < 2*(n:ℝ)^3*jetPhiLog := score_pos hn.1
  have hh := div_le_div_of_nonneg_right hl hk.le
  rw [add_assoc,add_div] at hh
  unfold score
  rw [add_assoc]
  exact hh.trans (add_le_add_right hc.le _)

theorem bound_of_base (hx : crossGoal) (hd : baseGoal) :
    Irrational sumFib ∧
    (⨆ w : ℝ, ⨆ (_ : Exceptional sumFib w), (w : EReal)) ≤ ((Numeric.ν : ℝ) : EReal) :=
  bound_of_estimates verified_count hx (arch_of_base hd)

end FibFrame.Gates
