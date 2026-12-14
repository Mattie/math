module

public import Bounds

@[expose] public section

namespace Multiplicity
open Filter PowerSeries
open scoped Topology

variable {K : Type*} [NormedField K] {f g : PowerSeries K} {r a : ℝ}

theorem converges_iff (hr : 0 < r) :
    ConvergesOn f r ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, weight f r i < ε := by
  constructor
  · exact fun h _ hε => h.eventually (gt_mem_nhds hε)
  intro h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (weight_nn hr _ _)] using h ε hε

theorem converges_poly (hr : 0 < r) (P : Polynomial K) :
    ConvergesOn (P : PowerSeries K) r := by
  apply (converges_iff hr).mpr
  intro ε he
  filter_upwards [eventually_gt_atTop P.natDegree] with i hi
  simpa [weight, Polynomial.coeff_eq_zero_of_natDegree_lt hi] using he

theorem ConvergesOn.shrink (hf : ConvergesOn f r) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    ConvergesOn f s := by
  apply (converges_iff hs).mpr
  intro ε he
  filter_upwards [hf.eventually (gt_mem_nhds he)] with i hi
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsr i)
    (norm_nonneg _)) hi

variable [IsUltrametricDist K]

theorem ConvergesOn.add (hf : ConvergesOn f r) (hg : ConvergesOn g r) (hr : 0 < r) :
    ConvergesOn (f+g) r := by
  apply (converges_iff hr).mpr
  intro ε he
  filter_upwards [hf.eventually (gt_mem_nhds he), hg.eventually (gt_mem_nhds he)] with i hi hj
  rw [weight, map_add]
  apply (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
    (pow_nonneg hr.le _)).trans_lt
  rw [max_mul_of_nonneg _ _ (pow_nonneg hr.le _)]
  exact max_lt hi hj

theorem ConvergesOn.mul (hf : ConvergesOn f r) (hg : ConvergesOn g r) (hr : 0 < r) :
    ConvergesOn (f*g) r := by
  obtain ⟨a,ha,ba⟩ := hf.bounded hr
  obtain ⟨b,hb,bb⟩ := hg.bounded hr
  apply (converges_iff hr).mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds (div_pos he hb)))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds (div_pos he ha)))
  filter_upwards [eventually_ge_atTop (N+M)] with k hk
  obtain ⟨i,j,hij,h⟩ := weight_mul_witness hr f g k
  rcases le_or_gt N i with hi | hi
  · exact h.trans_lt ((mul_le_mul_of_nonneg_left (bb j) (weight_nn hr _ _)).trans_lt
      ((lt_div_iff₀ hb).mp (hN i hi)))
  · rw [mul_comm (weight f r i)] at h
    exact h.trans_lt ((mul_le_mul_of_nonneg_left (ba i) (weight_nn hr _ _)).trans_lt
      ((lt_div_iff₀ ha).mp (hM j (by omega))))

theorem weight_deriv (hr : 0 < r) (f : PowerSeries K) (i : ℕ) :
    weight (derivative f) r i * r ≤ weight f r (i+1) := by
  rw [weight, coeff_derivative, norm_mul, mul_assoc, ← pow_succ, weight]
  have h : ‖(i:K)+1‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K (i+1)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) h) (pow_nonneg hr.le _)

theorem ConvergesOn.deriv (hf : ConvergesOn f r) (hr : 0 < r) :
    ConvergesOn (derivative f) r := by
  apply (converges_iff hr).mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds (mul_pos he hr)))
  filter_upwards [eventually_ge_atTop N] with i hi
  exact lt_of_mul_lt_mul_right ((weight_deriv hr f i).trans_lt (hN _ (Nat.le_succ_of_le hi))) hr.le

end Multiplicity
