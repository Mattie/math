module

public import StrongOverlapCount
public import StrongOverlapTaylor
public import StrongOverlapDebit

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciSpacing.Numeric

private theorem sum_indicator_subset {m : ℕ} (T : Finset ℕ) (f : ℕ → ℝ)
    (hT : T ⊆ range m) :
    (∑ t : Fin m, if t.val ∈ T then f t.val else 0) = ∑ t ∈ T, f t := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t ∈ T then f t else 0)]
  rw [← sum_filter]
  congr 1
  ext t
  exact mem_filter.trans (and_iff_right_of_imp (fun h => hT h))

theorem omittedLeftDebit_sum {n : ℕ} (z : Pick n) (hJ : hiStart n ≤ jetLength n) :
    (∑ t : Fin (jetLength n), omittedLeftDebit z t) =
      ∑ t ∈ unusedDepths z false, overlapHoleWeight n t := by
  apply sum_indicator_subset
  intro t ht
  exact mem_range.mpr ((mem_unusedDepths.mp ht).1.trans_le hJ)

private theorem tax_with_omitted {ι : Type*} (S : Finset ι) (q : ι → ℕ) (r : ι → Bool)
    (T U : Finset ℕ) (tax gain : ℕ → ℝ)
    (hInj : Set.InjOn q (S.filter fun i => r i = true))
    (hR : ∀ i ∈ S, r i = true → q i ∈ U)
    (hT : T ⊆ U) (hD : ∀ i ∈ S, r i = true → q i ∉ T)
    (hg : ∀ t ∈ T, gain t ≤ tax t) (htax : ∀ t ∈ U, 0 ≤ tax t) :
    (∑ i ∈ S, if r i then tax (q i) else 0)+(∑ t ∈ T, gain t) ≤
      ∑ t ∈ U, tax t := by
  classical
  let A := (S.filter fun i => r i = true).image q
  have hA : (∑ i ∈ S, if r i then tax (q i) else 0) = ∑ t ∈ A, tax t := by
    unfold A
    rw [sum_image hInj,sum_filter]
  have hAB : Disjoint A T := by
    rw [disjoint_left]
    intro j hj ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hD i (mem_filter.mp hi).1 (mem_filter.mp hi).2 ht
  have hU : A∪T ⊆ U := by
    intro j hj
    rcases mem_union.mp hj with ha|ht
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact hR i (mem_filter.mp hi).1 (mem_filter.mp hi).2
    · exact hT ht
  rw [hA]
  calc
    _ ≤ (∑ t ∈ A, tax t)+∑ t ∈ T,tax t := add_le_add_right (sum_le_sum hg) _
    _ = ∑ t ∈ A∪T,tax t := (sum_union hAB).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hU (fun t ht _ => htax t ht)

theorem strong_aggregateTax_bound {n : ℕ} (hn : 0 < n) (hN : topDeg n ≤ n)
    (hL : hiStart n ≤ n+1) (z : Pick n) :
    (∑ i ∈ divergentBand n, rightTax n (z (negRow i)))+
      (∑ t ∈ unusedDepths z true, overlapHoleWeight n t) ≤
      ∑ j ∈ range (n+1), tax n j := by
  let r (i : DivergentIndex n) := side (z (negRow i))
  change (∑ i ∈ divergentBand n, if r i then tax n (negExponent z i) else 0)+_ ≤ _
  refine tax_with_omitted (divergentBand n) (negExponent z) r (unusedDepths z true)
    (range (n+1)) (tax n) (overlapHoleWeight n) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy he
    have hx' : r x = true := (mem_filter.mp hx).2
    have hy' : r y = true := (mem_filter.mp hy).2
    exact negRow_injective n (z.injective (col_eq_of_depth_side (hx'.trans hy'.symm) he))
  · intro i _ _
    exact mem_range.mpr ((exponent_lt (z (negRow i))).trans_le (Nat.succ_le_succ hN))
  · intro t ht
    exact mem_range.mpr ((mem_unusedDepths.mp ht).1.trans_le hL)
  · intro i hi hr hm
    exact (mem_unusedDepths.mp hm).2 ⟨i,hi,hr,rfl⟩
  · intro t ht
    exact overlapHoleWeight_right_le_tax (mem_unusedDepths.mp ht).1 (overlap_bLevel_bound hn)
  · intro t _
    unfold tax
    exact sum_nonneg fun _ _ => le_max_left ..

theorem overlap_hiStart_le_jet_eventually : ∀ᶠ n : ℕ in atTop,
    hiStart n ≤ jetLength n := by
  have h := hiStart_lim.eventually_lt jetLength_lim (by
    norm_num [j,d,FibonacciSpacing.Numeric.neg,c,FibonacciSpacing.Numeric.e,v])
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hp
  exact_mod_cast ((div_lt_div_iff_of_pos_right (by exact_mod_cast hp : 0 < (n:ℝ))).mp hn).le

end FibFrame.Gates
