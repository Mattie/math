import MeanConditionalExpect

namespace PiClose

noncomputable section

open scoped BigOperators

theorem MeanLaw.integrable_sum {A I : Type*} [Fintype I] {p : MeanLaw A} {f : I → A → ℝ}
    (h : ∀ i, p.Integrable (f i)) : p.Integrable (fun a => ∑ i, f i a) := by
  classical
  simp_rw [MeanLaw.Integrable, Finset.mul_sum]
  exact summable_sum (fun i _ => h i)

theorem MeanLaw.expect_sum {A I : Type*} [Fintype I] {p : MeanLaw A} {f : I → A → ℝ}
    (h : ∀ i, p.Integrable (f i)) : p.expect (fun a => ∑ i, f i a) = ∑ i, p.expect (f i) := by
  simp only [MeanLaw.expect, Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun i _ => h i)

theorem MeanLaw.head_hazard_bounds {p : MeanLaw ℕ} {lo hi A : ℝ}
    (h : p.HasNatRatios lo hi A) (hlo : 0 ≤ lo) (hlo' : lo < 1)
    (hhi : 0 ≤ hi) (hhi' : hi < 1) (hA : 0 < A) (j : ℕ) :
    (1 - hi) / A ≤ meanHazard p.mass j ∧ meanHazard p.mass j ≤ 1 - lo :=
  meanHazard_bounds p.pos p.summable hlo hlo' hhi hhi' hA
    (fun j r => (h j r).1) (fun j r => (h j r).2) j

theorem meanCondHazard_bounds {n : ℕ} {p : MeanLaw (Fin n → ℕ)}
    {lo hi : Fin n → ℝ} {A : ℝ} (h : p.HasRatios lo hi A) (i : Fin n)
    (hlo : 0 ≤ lo i) (hlo' : lo i < 1) (hhi : 0 ≤ hi i) (hhi' : hi i < 1) (hA : 0 < A)
    (a : Fin n → ℕ) :
    (1 - hi i) / A ≤ meanCondHazard p a i ∧ meanCondHazard p a i ≤ 1 - lo i :=
  MeanLaw.head_hazard_bounds (meanCondHead_ratios h a i) hlo hlo' hhi hhi' hA (a i)

theorem meanCondHazard_pos {n : ℕ} (p : MeanLaw (Fin n → ℕ)) (a : Fin n → ℕ) (i : Fin n) :
    0 < meanCondHazard p a i :=
  meanHazard_pos (meanCondHead p a i).pos (meanCondHead p a i).summable (a i)

theorem meanCondHazard_lt_one {n : ℕ} (p : MeanLaw (Fin n → ℕ)) (a : Fin n → ℕ) (i : Fin n) :
    meanCondHazard p a i < 1 :=
  meanHazard_lt_one (meanCondHead p a i).pos (meanCondHead p a i).summable (a i)

theorem MeanLaw.head_firstMoment {p : MeanLaw ℕ} {lo hi A : ℝ}
    (h : p.HasNatRatios lo hi A) (hhi : 0 ≤ hi) (hhi' : hi < 1) (_hA : 0 < A) :
    p.Integrable (fun j => (j : ℝ)) := by
  have hg := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (show ‖hi‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hhi])
  apply (hg.mul_left (A * p.mass 0)).of_nonneg_of_le
  · intro j
    exact mul_nonneg (p.pos j).le (Nat.cast_nonneg _)
  · intro j
    have hB := (div_le_iff₀ (p.pos 0)).mp ((h 0 j).2)
    simp only [Nat.add_zero] at hB
    have hC := mul_le_mul_of_nonneg_right hB (show (0 : ℝ) ≤ j by positivity)
    simpa only [pow_one, mul_assoc, mul_left_comm, mul_comm] using hC

theorem MeanLaw.head_inverseExpectation {p : MeanLaw ℕ} {lo hi A : ℝ}
    (h : p.HasNatRatios lo hi A) (hlo : 0 ≤ lo) (hlo' : lo < 1)
    (hhi : 0 ≤ hi) (hhi' : hi < 1) (hA : 0 < A) :
    p.Integrable (fun j => (meanHazard p.mass j)⁻¹) ∧
    p.Integrable (fun j => (j : ℝ) + 1) ∧
    p.expect (fun j => (meanHazard p.mass j)⁻¹) = p.expect (fun j => (j : ℝ) + 1) ∧
    p.expect (fun j => (meanHazard p.mass j)⁻¹) ≤ ((1 - hi) / A)⁻¹ := by
  let d := (1 - hi) / A
  have hd : 0 < d := div_pos (sub_pos.mpr hhi') hA
  have hbound (j : ℕ) : (meanHazard p.mass j)⁻¹ ≤ d⁻¹ :=
    inv_anti₀ hd (p.head_hazard_bounds h hlo hlo' hhi hhi' hA j).1
  have hI : p.Integrable (fun j => (meanHazard p.mass j)⁻¹) :=
    p.integrable_of_bound (fun j => by
      rw [abs_of_pos (inv_pos.mpr (meanHazard_pos p.pos p.summable j))]
      exact hbound j)
  have hm := p.head_firstMoment h hhi hhi' hA
  refine ⟨hI, MeanLaw.integrable_add hm (p.integrable_const 1), ?_, ?_⟩
  · rw [MeanLaw.expect_add hm (p.integrable_const 1), p.expect_const, add_comm]
    simpa only [MeanLaw.expect, div_eq_mul_inv] using
      meanHazard_inverse_moment p.pos p.summable p.total hm
  · rw [← p.expect_const (d⁻¹)]
    exact MeanLaw.expect_mono hI (p.integrable_const _) hbound

theorem meanCondHazard_inverseExpectation {n : ℕ} {p : MeanLaw (Fin n → ℕ)}
    {lo hi : Fin n → ℝ} {A : ℝ} (h : p.HasRatios lo hi A) (i : Fin n)
    (hlo : 0 ≤ lo i) (hlo' : lo i < 1) (hhi : 0 ≤ hi i) (hhi' : hi i < 1)
    (hA : 0 < A) :
    p.Integrable (fun a => (meanCondHazard p a i)⁻¹) ∧
      p.Integrable (fun a => (a i : ℝ)) ∧
      p.expect (fun a => (meanCondHazard p a i)⁻¹) = 1 + p.expect (fun a => (a i : ℝ)) := by
  let f (q : MeanLaw ℕ) (j : ℕ) := (meanHazard q.mass j)⁻¹
  let g (_ : MeanLaw ℕ) (j : ℕ) := (j : ℝ) + 1
  let C := ((1 - hi i) / A)⁻¹
  have hF (q : MeanLaw ℕ) (hq : q.HasNatRatios (lo i) (hi i) A) :
      (∀ j, 0 ≤ f q j) ∧ q.Integrable (f q) ∧ 0 ≤ q.expect (f q) ∧ q.expect (f q) ≤ C := by
    obtain ⟨hf, _, _, hb⟩ := q.head_inverseExpectation hq hlo hlo' hhi hhi' hA
    have hp (j : ℕ) := (inv_pos.mpr (meanHazard_pos q.pos q.summable j)).le
    exact ⟨hp, hf, tsum_nonneg (fun j => mul_nonneg (q.pos j).le (hp j)), hb⟩
  have hG (q : MeanLaw ℕ) (hq : q.HasNatRatios (lo i) (hi i) A) :
      (∀ j, 0 ≤ g q j) ∧ q.Integrable (g q) ∧ 0 ≤ q.expect (g q) ∧ q.expect (g q) ≤ C := by
    obtain ⟨_, hg, he, hb⟩ := q.head_inverseExpectation hq hlo hlo' hhi hhi' hA
    have hp (j : ℕ) : 0 ≤ g q j := by dsimp [g]; positivity
    exact ⟨hp, hg, tsum_nonneg (fun j => mul_nonneg (q.pos j).le (hp j)), he ▸ hb⟩
  have hEq := meanCondFun_expect_congr h i f g
    (fun q hq => ⟨(hF q hq).1, (hF q hq).2.1, (hF q hq).2.2.2⟩)
    (fun q hq => ⟨(hG q hq).1, (hG q hq).2.1, (hG q hq).2.2.2⟩)
    (fun q hq => (q.head_inverseExpectation hq hlo hlo' hhi hhi' hA).2.2.1)
  have hg : p.Integrable (fun a => (a i : ℝ) + 1) := (meanCondFun_expect_bounds h i g hG).1
  have hgc : p.Integrable (fun a => (a i : ℝ)) := by
    exact hg.of_nonneg_of_le (fun a => mul_nonneg (p.pos a).le (Nat.cast_nonneg _))
      (fun a => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (p.pos a).le)
  refine ⟨(meanCondFun_expect_bounds h i f hF).1, hgc, ?_⟩
  change p.expect (fun a => (meanCondHazard p a i)⁻¹) =
    p.expect (fun a => (a i : ℝ) + 1) at hEq
  rw [hEq, MeanLaw.expect_add hgc (p.integrable_const 1), p.expect_const, add_comm]

theorem meanCondLogSurvival_expect {n : ℕ} {p : MeanLaw (Fin n → ℕ)}
    {lo hi : Fin n → ℝ} {A : ℝ} (h : p.HasRatios lo hi A) (i : Fin n)
    (hlo : 0 < lo i) (hlo' : lo i < 1) (hhi : 0 ≤ hi i) (hhi' : hi i < 1) (hA : 0 < A) :
    p.Integrable (fun a => meanCondLogSurvival p a i) ∧
      lo i ≤ p.expect (fun a => meanCondLogSurvival p a i) ∧
      p.expect (fun a => meanCondLogSurvival p a i) ≤ 1 := by
  apply meanCondFun_expect_bounds h i (fun q j => meanSurvivalLog q.mass j)
  intro q hq
  have hS (j : ℕ) : meanSurvival q.mass j ≤ 1 := by
    rw [← q.total, ← q.summable.sum_add_tsum_nat_add j]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ => (q.pos j).le))
  refine ⟨fun j => neg_nonneg.mpr (Real.log_nonpos (meanSurvival_pos q.pos q.summable j).le (hS j)), ?_⟩
  have hδ : 1 - lo i < 1 := by linarith
  have he := meanSurvival_entropy q.pos q.summable q.total hδ
    (fun j => (q.head_hazard_bounds hq hlo.le hlo' hhi hhi' hA j).2)
  simpa [MeanLaw.expect] using he

end

end PiClose
