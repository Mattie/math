module

public import Enclosure
public import Analytic

/- Thirty-two terms and two telescoping remainders. All numerical checks are kernel proofs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Finset Filter Topology
namespace MeasureScout.Enclosure

open Savings Density

set_option maxHeartbeats 6000000 in
lemma partial_exact : 18.65887491853906865882 < upto 32 ∧
    upto 32 < 18.65887491853906865883 := by
  norm_num [upto, sum_range_succ, bundle, Savings.kernel]

set_option maxHeartbeats 2000000 in
lemma tail_numeric : 0.00024409321743485161 < residual low high 32 ∧
    residual high low 32 < 0.00024409321743487285 := by
  norm_num [residual,slope,arg,high,low]

theorem I_bounds : 18.65911901175650351 < I ∧ I < 18.659119011756503532 := by
  obtain ⟨hl,hu⟩ := bracket 32
  constructor <;> linarith [partial_exact,tail_numeric]

theorem C_bounds : 13.78197518734560181 < C ∧ C < 13.78197518734560182 := by
  have hl : (3.14159265358979323846:ℝ)^2 < π^2 := by nlinarith [pi_gt_d20]
  have hu : π^2 < (3.14159265358979323847:ℝ)^2 := by nlinarith [pi_lt_d20,pi_pos]
  unfold C c
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith [I_bounds]

theorem quotient_bounds :
    2.761370080160103795 < 1556 / (16*(49-C)) ∧
    1556 / (16*(49-C)) < 2.761370080160103797 := by
  have hp : 0 < 16*(49-C) := by linarith [C_bounds]
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [C_bounds]

end MeasureScout.Enclosure
