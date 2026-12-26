import MeanOrderCount

namespace PiClose

noncomputable section

open scoped BigOperators
open Set

def meanSurvival (p : ℕ → ℝ) (j : ℕ) : ℝ := ∑' r : ℕ, p (r + j)

def meanHazard (p : ℕ → ℝ) (j : ℕ) : ℝ := p j / meanSurvival p j

theorem meanSurvival_pos {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) (hs : Summable p) (j : ℕ) :
    0 < meanSurvival p j :=
  (hp j).trans_le (by
    simpa [meanSurvival] using ((summable_nat_add_iff j).mpr hs).le_tsum 0
      (fun r _ => (hp (r + j)).le))

theorem meanSurvival_next {p : ℕ → ℝ} (hs : Summable p) (j : ℕ) :
    meanSurvival p j = p j + meanSurvival p (j + 1) := by
  rw [meanSurvival, ((summable_nat_add_iff j).mpr hs).tsum_eq_zero_add]
  simp only [zero_add, meanSurvival, add_assoc, Nat.add_comm 1 j]

theorem meanHazard_pos {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) (hs : Summable p) (j : ℕ) :
    0 < meanHazard p j := div_pos (hp j) (meanSurvival_pos hp hs j)

theorem meanHazard_lt_one {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) (hs : Summable p) (j : ℕ) :
    meanHazard p j < 1 := by
  rw [meanHazard, div_lt_one (meanSurvival_pos hp hs j), meanSurvival_next hs j]
  exact lt_add_of_pos_right _ (meanSurvival_pos hp hs (j + 1))

theorem meanHazard_bounds {p : ℕ → ℝ} (hp : ∀ j, 0 < p j) (hs : Summable p)
    {l u A : ℝ} (hl : 0 ≤ l) (hlt : l < 1) (hu : 0 ≤ u) (hut : u < 1)
    (hA : 0 < A)
    (hlo : ∀ j r, l ^ r ≤ p (r + j) / p j)
    (hhi : ∀ j r, p (r + j) / p j ≤ A * u ^ r) (j : ℕ) :
    (1 - u) / A ≤ meanHazard p j ∧ meanHazard p j ≤ 1 - l := by
  have hsum := ((summable_nat_add_iff j).mpr hs).div_const (p j)
  have h₁ := (summable_geometric_of_lt_one hl hlt).tsum_le_tsum (hlo j) hsum
  have h₂ := hsum.tsum_le_tsum (hhi j) ((summable_geometric_of_lt_one hu hut).mul_left A)
  rw [tsum_geometric_of_lt_one hl hlt, tsum_div_const] at h₁
  rw [tsum_mul_left, tsum_geometric_of_lt_one hu hut, tsum_div_const] at h₂
  change (1 - l)⁻¹ ≤ meanSurvival p j / p j at h₁
  change meanSurvival p j / p j ≤ A * (1 - u)⁻¹ at h₂
  have hS := meanSurvival_pos hp hs j
  have hll := sub_pos.mpr hlt
  have huu := sub_pos.mpr hut
  have h₁' : p j ≤ meanSurvival p j * (1 - l) := by
    rw [← one_div] at h₁
    simpa only [one_mul] using (div_le_div_iff₀ hll (hp j)).mp h₁
  have h₂' : meanSurvival p j * (1 - u) ≤ A * p j := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (hp j) huu] at h₂
    exact h₂
  exact ⟨(div_le_div_iff₀ hA hS).mpr (by simpa [mul_comm] using h₂'), (div_le_iff₀ hS).mpr (by simpa [mul_comm] using h₁')⟩

theorem meanSurvival_indicator {p : ℕ → ℝ} (hs : Summable p)
    (hp : ∀ j, 0 ≤ p j) (k : ℕ) :
    (∑' j : ℕ, if k ≤ j then p j else 0) = meanSurvival p k := by
  classical
  let f (j : ℕ) := if k ≤ j then p j else 0
  have hf : Summable f :=
    hs.of_nonneg_of_le (fun j => by dsimp [f]; split <;> simp_all) (fun j => by dsimp [f]; split <;> simp_all)
  have h₁ : ∑ j ∈ Finset.range k, f j = 0 :=
    Finset.sum_eq_zero (fun j hj => by
      have hj' := Nat.not_le_of_gt (Finset.mem_range.mp hj)
      simp [f, hj'])
  have h₂ : ∀ j : ℕ, f (j + k) = p (j + k) := by
    intro j
    simp [f]
  change (∑' j, f j) = _
  rw [← hf.sum_add_tsum_nat_add k, h₁, zero_add]
  exact tsum_congr h₂

theorem meanSurvival_tsum {p : ℕ → ℝ} (hs : Summable p)
    (hp : ∀ j, 0 ≤ p j) (hm : Summable fun j => p j * (j + 1 : ℝ)) :
    (∑' k, meanSurvival p k) = ∑' j, p j * (j + 1 : ℝ) := by
  classical
  let f (j k : ℕ) := if k ≤ j then p j else 0
  have hrow (j : ℕ) : Summable (f j) := summable_of_ne_finset_zero
    (s := Finset.range (j + 1)) (fun k hk => by
      have h' : ¬ k ≤ j := by simpa using hk
      simp [f, h'])
  have hrow' (j : ℕ) : (∑' k, f j k) = p j * (j + 1 : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range (j + 1)) (fun k hk => by
      have h' : ¬ k ≤ j := by simpa using hk
      simp [f, h'])]
    calc
      (∑ k ∈ Finset.range (j + 1), f j k) = ∑ _k ∈ Finset.range (j + 1), p j := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ j := by simpa using hk
        simp [f, hk']
      _ = _ := by simp; ring
  have hf : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (fun q => by
      dsimp [Function.uncurry, f]; split <;> simp_all)).mpr
    exact ⟨hrow, hm.congr (fun j => (hrow' j).symm)⟩
  calc
    (∑' k, meanSurvival p k) = ∑' k, ∑' j, f j k :=
      tsum_congr (fun k => (meanSurvival_indicator hs hp k).symm)
    _ = ∑' j, ∑' k, f j k := hf.tsum_comm
    _ = _ := tsum_congr hrow'

theorem meanHazard_inverse_moment {p : ℕ → ℝ} (hp : ∀ j, 0 < p j)
    (hs : Summable p) (ht : (∑' j, p j) = 1)
    (hm : Summable fun j => p j * (j : ℝ)) :
    (∑' j, p j / meanHazard p j) = 1 + ∑' j, p j * (j : ℝ) := by
  have he (j : ℕ) : p j / meanHazard p j = meanSurvival p j := by
    rw [meanHazard]
    field_simp [(hp j).ne', (meanSurvival_pos hp hs j).ne']
  have hm' : Summable (fun j => p j * (j + 1 : ℝ)) := by
    simpa only [mul_add, mul_one] using hm.add hs
  rw [tsum_congr he, meanSurvival_tsum hs (fun j => (hp j).le) hm']
  rw [show (fun j : ℕ => p j * (j + 1 : ℝ)) = fun j => p j * j + p j from
    funext (fun j => by ring), hm.tsum_add hs, ht, add_comm]

end

end PiClose



