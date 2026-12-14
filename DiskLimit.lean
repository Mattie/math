module

public import ProductLast

@[expose] public section

namespace Multiplicity
open PowerSeries Filter
open scoped Topology
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r δ : ℝ}
  {F : ℕ → PowerSeries K}

theorem increment_bound (hr : 0 < r) (hδ : 0 < δ) (hd : δ < 1)
    (h : ∀ n, Bound (F (n+1) - F n) r (δ^(n+1))) {n m : ℕ} (hn : n ≤ m) :
    Bound (F m - F n) r (δ^(n+1)) := by
  induction m, hn using Nat.le_induction with
  | base =>
    intro i
    simp only [sub_self,weight,map_zero,norm_zero,zero_mul]; positivity
  | succ m hm ih =>
    have hm' := (h m).mono (pow_le_pow_of_le_one hδ.le hd.le (Nat.succ_le_succ hm))
    simpa only [sub_add_sub_cancel] using hm'.add ih hr

theorem disk_limit [CompleteSpace K] (hr : 0 < r) (hδ : 0 < δ) (hd : δ < 1)
    (hc : ∀ n, ConvergesOn (F n) r)
    (h : ∀ n, Bound (F (n+1) - F n) r (δ^(n+1))) :
    ∃ f : PowerSeries K, ConvergesOn f r ∧ ∀ n, Bound (f-F n) r (δ^(n+1)) := by
  have hlim : Tendsto (fun n : ℕ => δ^(n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hδ.le hd).comp (tendsto_add_atTop_nat 1)
  have hC (i : ℕ) : CauchySeq (fun n => coeff i (F n)) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := (hlim.eventually (gt_mem_nhds (mul_pos hε (pow_pos hr i)))).exists
    refine ⟨N,fun m hm => ?_⟩
    rw [dist_eq_norm]
    have h' := increment_bound hr hδ hd h hm i
    rw [weight,map_sub] at h'
    exact lt_of_mul_lt_mul_right (h'.trans_lt hN) (pow_pos hr i).le
  choose a ha using fun i => cauchySeq_tendsto_of_complete (hC i)
  let f := PowerSeries.mk a
  have hb (n : ℕ) : Bound (f-F n) r (δ^(n+1)) := by
    intro i
    rw [weight,map_sub,show coeff i f = a i by simp [f]]
    apply le_of_tendsto (((ha i).sub_const (coeff i (F n))).norm.mul_const (r^i))
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa only [weight,map_sub] using increment_bound hr hδ hd h hm i
  refine ⟨f,(converges_iff hr).mpr ?_,hb⟩
  intro ε hε
  obtain ⟨N,hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  filter_upwards [(hc N).eventually (gt_mem_nhds hε)] with i hi
  have h' := weight_add hr (f-F N) (F N) i
  rw [sub_add_cancel] at h'
  exact h'.trans_lt (max_lt ((hb N i).trans_lt hN) hi)
end Multiplicity
