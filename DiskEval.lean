module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import ProductLast
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

namespace Multiplicity
open PowerSeries Filter
open scoped Topology
variable {K : Type*} [NormedField K]

noncomputable def value (f : PowerSeries K) (z : K) := ∑' i : ℕ, coeff i f * z^i

theorem value_poly (P : Polynomial K) (z : K) : value (P:PowerSeries K) z = P.eval z := by
  unfold value
  rw [tsum_eq_sum (s := P.support),Polynomial.eval_eq_sum,Polynomial.sum]
  · simp
  intro i hi
  simp [Polynomial.notMem_support_iff.mp hi]

variable [IsUltrametricDist K]

theorem ultraNA (K : Type*) [NormedField K] [IsUltrametricDist K] : NonarchimedeanRing K where
  toIsTopologicalRing := inferInstance
  is_nonarchimedean U hU := by
    obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hU
    let V : OpenAddSubgroup K :=
      { carrier := Metric.ball 0 ε
        add_mem' := by
          intro a b ha hb
          simp only [Metric.mem_ball,dist_zero_right] at *
          exact (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)
        zero_mem' := Metric.mem_ball_self hε
        neg_mem' := by intro a ha; simpa using ha
        isOpen' := Metric.isOpen_ball }
    exact ⟨V,h⟩

variable [CompleteSpace K] {r : ℝ} {f g : PowerSeries K} {z : K}

theorem eval_sum (hf : ConvergesOn f r) (hz : ‖z‖ ≤ r) :
    Summable (fun i : ℕ => coeff i f * z^i) := by
  let _ := ultraNA K
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hf.eventually (gt_mem_nhds hε)] with i hi
  rw [dist_zero_right,norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz i)
    (norm_nonneg _)).trans_lt hi

set_option maxHeartbeats 600000 in
theorem value_mul (hf : ConvergesOn f r) (hg : ConvergesOn g r) (hz : ‖z‖ ≤ r) :
    value (f*g) z = value f z * value g z := by
  let _ := ultraNA K
  have h := eval_sum hf hz
  have h' := eval_sum hg hz
  unfold value
  rw [h.tsum_mul_tsum_eq_tsum_sum_antidiagonal h' (h.mul_of_nonarchimedean h')]
  apply tsum_congr
  intro i
  rw [coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.mem_antidiagonal.mp hx,pow_add,mul_mul_mul_comm]
end Multiplicity
