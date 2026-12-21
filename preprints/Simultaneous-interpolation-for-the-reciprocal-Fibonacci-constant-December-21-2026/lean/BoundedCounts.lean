module

public import MinorGoal
public import Radius

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter FibonacciSpacing FibonacciPrimary
namespace FibFrame.Gates

abbrev total (n : ℕ) := equations n (jetLength n)
abbrev topDeg (n : ℕ) := inputDegree n (jetLength n)
abbrev Row (n : ℕ) := Target n (jetLength n)
abbrev Col (n : ℕ) := Source (topDeg n+1)
abbrev Pick (n : ℕ) := Selection n (jetLength n)
abbrev Grid (n : ℕ) := Fin (gridCount n)

theorem R_small : (Numeric.R:ℝ) < 1 := by
  norm_num [Numeric.R,Numeric.j,Numeric.d,Numeric.neg,Numeric.c,Numeric.e,Numeric.v,
    Numeric.D,Numeric.pos,Numeric.a,Numeric.b,Numeric.u,Numeric.z,Numeric.i,Numeric.M,Numeric.l,Numeric.r]

theorem verified_count : countGoal := by
  filter_upwards [equation_count_lim.eventually (gt_mem_nhds R_small),eventually_gt_atTop (0:ℕ)]
    with n hn hn0
  have he : (total n:ℝ) < (n:ℝ) := by
    simpa using (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp hn
  exact_mod_cast he.le

theorem topDeg_le : ∀ᶠ n : ℕ in atTop, topDeg n ≤ n := by
  filter_upwards [inputDegree_lim.eventually (gt_mem_nhds (by linarith [R_small] :
    (Numeric.R:ℝ)/2 < 1)),eventually_gt_atTop (0:ℕ)] with n hn hn0
  have he : (topDeg n:ℝ) < (n:ℝ) := by
    simpa using (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp hn
  exact_mod_cast he.le

theorem total_eq (n : ℕ) :
    total n = (Fintype.card (RootIndex n) + gridCount n) + (jetLength n + jetLength n) := by
  rw [total,← target_card]
  simp only [Target,AnalyticCoord,FiniteCoord,Fintype.card_sum,Fintype.card_fin]

theorem counts_all : ∀ᶠ n : ℕ in atTop, 0 < n ∧ total n ≤ n ∧ topDeg n ≤ n ∧
    Fintype.card (RootIndex n) ≤ n ∧ gridCount n ≤ n ∧ Fintype.card (Row n) ≤ n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),show ∀ᶠ n : ℕ in atTop, total n ≤ n from verified_count,
    topDeg_le] with n hn ht hd
  have hm := total_eq n
  refine ⟨hn,ht,hd,by omega,by omega,?_⟩
  exact (target_card n _).le.trans ht

end FibFrame.Gates
