module

public import LambertGap.UnequalCriterion
public import LambertGap.UnequalPanelData
public import LambertGap.UnequalTopPanel

@[expose] public section

/-! The signed-degree bound for the unequal determinant. -/
namespace LambertGap.RootLocal

open Filter Finset UnequalCutoff
open scoped Topology

private noncomputable def headMajorant (N : ℕ) : ℝ :=
  (1+177/320) * ((∑ k ∈ Icc 1 ⌊(1/64 : ℝ)*N⌋₊, (k.totient : ℝ))/(N : ℝ)^2) -
    ((177/160)^2/4) * ((∑ k ∈ Icc 1 ⌊(1/64 : ℝ)*N⌋₊, (k.totient : ℝ)/k)/(N : ℝ))

private noncomputable def headArea : ℝ := (1+177/320)*(1/64)^2/2 - (177/160)^2*(1/64)/4

private theorem tendsto_headMajorant :
    Tendsto headMajorant atTop (𝓝 (6/Real.pi^2*headArea)) := by
  have h₁ := tendsto_totient_sum_scaled (x := 1/64) (by norm_num)
  have h₂ := tendsto_totient_inverseMoment_scaled (x := 1/64) (by norm_num)
  have h : (1+177/320)*(3/Real.pi^2*(1/64)^2) -
      (177/160)^2/4*(6/Real.pi^2*(1/64)) = 6/Real.pi^2*headArea := by
    unfold headArea
    ring
  rw [← h]
  exact (h₁.const_mul (1+177/320)).sub (h₂.const_mul ((177/160)^2/4))

private theorem poleProfile_le_head {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    unequalPoleProfile ((k : ℝ)/(160*n)) ≤ 1+177/320 - (177/160)^2/4*(160*n)/k := by
  rw [unequalPoleProfile_eq_sample n k hn hk]
  have h := div_le_div_of_nonneg_right (signedAllowance_unequal_le_head n k hk)
    (by positivity : (0 : ℝ) ≤ 160*n)
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hke : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  convert h using 1
  first | rfl | (field_simp; ring)

private theorem poleHead_le_majorant (n : ℕ) (hn : 0 < n) :
    polePanelSum 0 (1/64) (160*n) ≤ headMajorant (160*n) := by
  let N := 160*n
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by dsimp [N]; omega)
  unfold polePanelSum headMajorant
  simp only [zero_mul, Nat.floor_zero]
  have hIoc : Ioc 0 ⌊(1/64 : ℝ)*(N : ℝ)⌋₊ = Icc 1 ⌊(1/64 : ℝ)*(N : ℝ)⌋₊ := by
    ext k
    simp only [mem_Ioc, mem_Icc]
    omega
  change (∑ k ∈ Ioc 0 ⌊(1/64 : ℝ)*(N : ℝ)⌋₊, _) / (N : ℝ)^2 ≤ _
  rw [hIoc]
  calc
    _ ≤ (∑ k ∈ Icc 1 ⌊(1/64 : ℝ)*N⌋₊,
        (k.totient : ℝ)*(1+177/320 - (177/160)^2/4*(N : ℝ)/k))/(N : ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro k hk
      have h := poleProfile_le_head hn (by have := (mem_Icc.mp hk).1; omega : 0 < k)
      push_cast [N]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      change _ = (1+177/320) * ((∑ k ∈ Icc 1 ⌊(1/64 : ℝ)*N⌋₊, (k.totient : ℝ))/(N : ℝ)^2) -
        ((177/160)^2/4) * ((∑ k ∈ Icc 1 ⌊(1/64 : ℝ)*N⌋₊, (k.totient : ℝ)/k)/(N : ℝ))
      simp only [div_eq_mul_inv, mul_sum, sum_mul, mul_sub, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      field_simp [hN]

private theorem unequalSignedDegree_div_eq (n : ℕ) (hn : 0 < n) :
    (unequalSignedDegree n : ℝ)/(160*(n : ℝ))^3 = polePanelSum 0 (174/160) (160*n) := by
  let f := fun k : ℕ => (k.totient : ℝ)*unequalPoleProfile ((k : ℝ)/(160*(n : ℝ)))
  have hs : (∑ i ∈ Finset.range (174*n-1), f (i+1)) = ∑ k ∈ Icc 1 (174*n-1), f k := by
    apply sum_bij (fun i _ => i+1)
    · intro i hi
      have := mem_range.mp hi
      exact mem_Icc.mpr (by omega)
    · intro i _ j _ h
      omega
    · intro k hk
      have := mem_Icc.mp hk
      exact ⟨k-1, mem_range.mpr (by omega), by omega⟩
    · intros
      rfl
  have hend : f (174*n) = 0 := by
    unfold f
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have heq : ((174*n : ℕ) : ℝ)/(160*(n : ℝ)) = 174/160 := by
      push_cast
      field_simp
    rw [heq, unequalPoleProfile_eq_on_top (by norm_num : (174/160 : ℝ) ∈ Set.Icc _ _)]
    ring
  have hsum : (∑ k ∈ Icc 1 (174*n-1), f k) = ∑ k ∈ Icc 1 (174*n), f k := by
    apply sum_subset (fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by
      have := (mem_Icc.mp hk).2
      omega⟩)
    intro k hk hk'
    have hk₁ := mem_Icc.mp hk
    have hk₂ : ¬(1 ≤ k ∧ k ≤ 174*n-1) := fun h => hk' (mem_Icc.mpr h)
    rw [show k = 174*n by omega, hend]
  have hfloor : ⌊(174/160 : ℝ)*((160*n : ℕ) : ℝ)⌋₊ = 174*n := by
    rw [show (174/160 : ℝ)*((160*n : ℕ) : ℝ) = ((174*n : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_natCast]
  have hIoc : Ioc 0 (174*n) = Icc 1 (174*n) := by
    ext k
    simp only [mem_Ioc, mem_Icc]
    omega
  have hn0 : (160*(n : ℝ)) ≠ 0 := by positivity
  unfold polePanelSum unequalSignedDegree
  rw [zero_mul, Nat.floor_zero, hfloor, hIoc, Int.cast_sum]
  push_cast
  change _ = (∑ k ∈ Icc 1 (174*n), f k)/(160*(n : ℝ))^2
  rw [← hsum, ← hs, div_eq_mul_inv, sum_mul, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  unfold f
  rw [unequalPoleProfile_eq_sample _ _ hn (by omega)]
  field_simp

/-- The totient-weighted signed allowances satisfy the degree bound in the
irrationality criterion. -/
theorem unequalSignedDegreeEstimate : UnequalSignedDegreeEstimate := by
  obtain ⟨_, g, L, hmaj, hlim, hL⟩ := checkedArea_sound _ checkedArea_unequalPanels
  have hlim' := tendsto_headMajorant.add hlim
  have hbudget : headArea + (264506457477 : ℝ)/(areaUnits : ℝ) < 259918/1000000 := by
    norm_num [headArea, areaUnits]
  have hpi : (0 : ℝ) < Cutoff.piLower := by norm_num [Cutoff.piLower]
  have hsquare : Cutoff.piLower^2 ≤ Real.pi^2 := by
    gcongr
    exact Cutoff.piLower_lt.le
  let target : ℝ := 6*(259918/1000000)/Cutoff.piLower^2
  have hstrict : 6/Real.pi^2*headArea+L < target := calc
    _ ≤ 6/Real.pi^2*(headArea+(264506457477 : ℝ)/(areaUnits : ℝ)) := by
      rw [mul_add]
      exact add_le_add_right hL _
    _ < 6/Real.pi^2*(259918/1000000) :=
      mul_lt_mul_of_pos_left hbudget (by positivity)
    _ ≤ target := by
      unfold target
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsquare
  have htop : Tendsto (fun n : ℕ => 160*n) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  intro ε hε
  filter_upwards [htop.eventually (hlim'.eventually_lt_const hstrict),
    htop.eventually hmaj, eventually_gt_atTop (0 : ℕ)] with n hsmall hbound hn
  have hfin : (unequalSignedDegree n : ℝ)/(160*(n : ℝ))^3 < target := calc
    _ = polePanelSum 0 (174/160) (160*n) := unequalSignedDegree_div_eq n hn
    _ = polePanelSum 0 (1/64) (160*n) + polePanelSum (1/64) (174/160) (160*n) :=
      (polePanelSum_add (by norm_num) (by norm_num) _).symm
    _ ≤ headMajorant (160*n) + g (160*n) := add_le_add (poleHead_le_majorant n hn) (by
      norm_num at hbound ⊢
      exact hbound)
    _ < target := hsmall
  have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < (160*(n : ℝ))^3)).mp hfin
  have ht : target*(160*(n : ℝ))^3 = signedDegreeUpperRate*(n : ℝ)^3 := by
    unfold target signedDegreeUpperRate
    ring
  rw [ht] at h
  exact h.le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (by positivity))

end LambertGap.RootLocal
