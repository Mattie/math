import MeanHazard

namespace PiClose

noncomputable section

open scoped BigOperators

def meanSurvivalLog (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  - Real.log (meanSurvival p j)

theorem meanSurvivalLog_step {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) (hs : Summable p) (j : ℕ) :
    meanSurvivalLog p (j + 1) - meanSurvivalLog p j = - Real.log (1 - meanHazard p j) := by
  have h₁ := (meanSurvival_pos hp hs j).ne'
  have h₂ := (meanSurvival_pos hp hs (j + 1)).ne'
  have he : 1 - meanHazard p j = meanSurvival p (j + 1) / meanSurvival p j := by
    rw [meanHazard, sub_div' h₁, meanSurvival_next hs j]
    congr 1
    ring
  rw [meanSurvivalLog, meanSurvivalLog, he, Real.log_div h₂ h₁]
  ring

theorem meanSurvivalLog_weighted_step {p : ℕ → ℝ} (hp : ∀ j, 0 < p j)
    (hs : Summable p) (j : ℕ) :
    p j * (1 - meanHazard p j) ≤
      meanSurvival p (j + 1) * (meanSurvivalLog p (j + 1) - meanSurvivalLog p j) ∧
    meanSurvival p (j + 1) * (meanSurvivalLog p (j + 1) - meanSurvivalLog p j) ≤ p j := by
  have hS := meanSurvival_pos hp hs j
  have hS' := meanSurvival_pos hp hs (j + 1)
  let x := 1 - meanHazard p j
  have hx : 0 < x := sub_pos.mpr (meanHazard_lt_one hp hs j)
  have he : x = meanSurvival p (j + 1) / meanSurvival p j := by
    dsimp [x]
    rw [meanHazard, sub_div' hS.ne', meanSurvival_next hs j]
    congr 1
    ring
  have hlo : 1 - x ≤ - Real.log x := by linarith [Real.log_le_sub_one_of_pos hx]
  have hhi : - Real.log x ≤ x⁻¹ - 1 := by linarith [Real.one_sub_inv_le_log_of_pos hx]
  have h₁ : meanSurvival p (j + 1) * (1 - x) = p j * x := by
    rw [he]
    field_simp
    have h := meanSurvival_next hs j
    nlinarith
  have h₂ : meanSurvival p (j + 1) * (x⁻¹ - 1) = p j := by
    rw [he, inv_div]
    field_simp
    have h := meanSurvival_next hs j
    nlinarith
  rw [meanSurvivalLog_step hp hs]
  exact ⟨h₁ ▸ mul_le_mul_of_nonneg_left hlo hS'.le,
    h₂ ▸ mul_le_mul_of_nonneg_left hhi hS'.le⟩

set_option maxHeartbeats 800000 in
/-- The expected negative log survival differs from one by at most the uniform hazard bound. -/
theorem meanSurvival_entropy {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) (hs : Summable p)
    (ht : (∑' j, p j) = 1) {δ : ℝ} (_hδ : δ < 1)
    (hb : ∀ j, meanHazard p j ≤ δ) :
    Summable (fun j => p j * meanSurvivalLog p j) ∧
      1 - δ ≤ (∑' j, p j * meanSurvivalLog p j) ∧
      (∑' j, p j * meanSurvivalLog p j) ≤ 1 := by
  classical
  let d (k : ℕ) := meanSurvivalLog p (k + 1) - meanSurvivalLog p k
  have hd : ∀ k, 0 ≤ d k := by
    intro k
    rw [show d k = - Real.log (1 - meanHazard p k) from meanSurvivalLog_step hp hs k]
    exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (meanHazard_lt_one hp hs k).le)
      (by linarith [meanHazard_pos hp hs k]))
  let f (k j : ℕ) := if k < j then d k * p j else 0
  have hrow (k : ℕ) : Summable (f k) := by
    apply (hs.mul_left (d k)).of_nonneg_of_le
    · intro j
      dsimp [f]
      split
      · exact mul_nonneg (hd k) (hp j).le
      · rfl
    · intro j
      dsimp [f]
      split
      · rfl
      · exact mul_nonneg (hd k) (hp j).le
  have hrow' (k : ℕ) : (∑' j, f k j) = meanSurvival p (k + 1) * d k := by
    have he (j : ℕ) : f k j = d k * (if k + 1 ≤ j then p j else 0) := by
      by_cases h : k < j
      · simp [f, h, Nat.succ_le_of_lt h]
      · have hn : ¬ k + 1 ≤ j := by omega
        simp [f, h, hn]
    rw [tsum_congr he, tsum_mul_left, meanSurvival_indicator hs (fun j => (hp j).le), mul_comm]
  have hB : Summable (fun k => meanSurvival p (k + 1) * d k) :=
    hs.of_nonneg_of_le (fun k => mul_nonneg (meanSurvival_pos hp hs _).le (hd k))
      (fun k => (meanSurvivalLog_weighted_step hp hs k).2)
  have hf : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun q => by
      dsimp [Function.uncurry, f]; split; exact mul_nonneg (hd _) (hp _).le; rfl)).mpr
      ⟨hrow, hB.congr (fun k => (hrow' k).symm)⟩
  have hcol' (j : ℕ) : (∑' k, f k j) = p j * meanSurvivalLog p j := by
    rw [tsum_eq_sum (s := Finset.range j) (fun k hk => by
      have hn : ¬ k < j := fun he => hk (Finset.mem_range.mpr he)
      simp [f, hn])]
    have hsum : ∑ k ∈ Finset.range j, f k j = (∑ k ∈ Finset.range j, d k) * p j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k hk => by simp [f, Finset.mem_range.mp hk])
    rw [hsum, show (∑ k ∈ Finset.range j, d k) = meanSurvivalLog p j - meanSurvivalLog p 0 from
      Finset.sum_range_sub _ _, show meanSurvivalLog p 0 = 0 by simp [meanSurvivalLog, meanSurvival, ht]]
    ring
  have hswap : Summable (Function.uncurry (fun j k => f k j)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hf
  have hc := ((summable_prod_of_nonneg (fun q : ℕ × ℕ => by
    dsimp [Function.uncurry, f]; split; exact mul_nonneg (hd _) (hp _).le; rfl)).mp hswap).2
  have he : (∑' j, p j * meanSurvivalLog p j) = ∑' k, meanSurvival p (k + 1) * d k := by
    simp_rw [← hrow', ← hcol']
    exact hf.tsum_comm
  refine ⟨hc.congr hcol', ?_, ?_⟩
  · rw [he, show 1 - δ = (∑' k, (1 - δ) * p k) by rw [tsum_mul_left, ht, mul_one]]
    exact (hs.mul_left (1 - δ)).tsum_le_tsum (fun k => by
      have ha := mul_le_mul_of_nonneg_right (sub_le_sub_left (hb k) 1) (hp k).le
      exact ha.trans (by simpa [mul_comm] using (meanSurvivalLog_weighted_step hp hs k).1)) hB
  · rw [he, ← ht]
    exact hB.tsum_le_tsum (fun k => (meanSurvivalLog_weighted_step hp hs k).2) hs

end

end PiClose
