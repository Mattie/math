import MeanJointMoments

namespace PiClose

noncomputable section

open scoped BigOperators Topology
open Filter

def meanLogHazard {n : ℕ} (p : MeanLaw (Fin n → ℕ)) (k : Fin n → ℝ)
    (a : Fin n → ℕ) (i : Fin n) : ℝ :=
  Real.log (meanCondHazard p a i / k i)

def meanJointEntropy {n : ℕ} (p : MeanLaw (Fin n → ℕ)) : ℝ :=
  p.expect (fun a => -Real.log (p.mass a))

theorem meanLogHazard_integrable {n : ℕ} {p : MeanLaw (Fin n → ℕ)}
    {lo hi k : Fin n → ℝ} {A : ℝ} (h : p.HasRatios lo hi A) (i : Fin n)
    (hlo : 0 ≤ lo i) (hlo' : lo i < 1) (hhi : 0 ≤ hi i) (hhi' : hi i < 1)
    (hA : 0 < A) (hk : 0 < k i) :
    p.Integrable (fun a => meanLogHazard p k a i) := by
  let d := (1 - hi i) / A
  have hd : 0 < d := div_pos (sub_pos.mpr hhi') hA
  refine p.integrable_of_bound (C := -Real.log d + |Real.log (k i)|) (fun a => ?_)
  have hp := meanCondHazard_pos p a i
  have hu := meanCondHazard_lt_one p a i
  dsimp [meanLogHazard]
  rw [Real.log_div hp.ne' hk.ne']
  apply (abs_sub _ _).trans
  rw [abs_of_nonpos (Real.log_nonpos hp.le hu.le)]
  apply add_le_add_left
  exact neg_le_neg (Real.log_le_log hd (meanCondHazard_bounds h i hlo hlo' hhi hhi' hA a).1)

theorem meanCondMass_eq_hazard_mul_survival {n : ℕ} (p : MeanLaw (Fin n → ℕ))
    (a : Fin n → ℕ) (i : Fin n) :
    meanCondMass p a i =
      meanCondHazard p a i * meanSurvival (meanCondHead p a i).mass (a i) := by
  rw [meanCondHazard, meanHazard, div_mul_cancel₀ _
    (meanSurvival_pos (meanCondHead p a i).pos (meanCondHead p a i).summable (a i)).ne']
  rfl

theorem meanEntropy_pointwise {n : ℕ} (p : MeanLaw (Fin n → ℕ)) (k : Fin n → ℝ)
    (hk : ∀ i, 0 < k i) (a : Fin n → ℕ) :
    -Real.log (p.mass a) + (∑ i, Real.log (k i)) + (∑ i, meanLogHazard p k a i) =
      ∑ i, meanCondLogSurvival p a i := by
  have hmass : ∀ i, meanCondMass p a i ≠ 0 := fun i => ((meanCondHead p a i).pos (a i)).ne'
  have h0 : Real.log (p.mass a) = ∑ i, Real.log (meanCondMass p a i) := by
    rw [meanCondMass_factor]
    exact Real.log_prod (fun i _ => hmass i)
  have h1 (i : Fin n) : Real.log (meanCondMass p a i) =
      Real.log (k i) + meanLogHazard p k a i - meanCondLogSurvival p a i := by
    have hh := (meanCondHazard_pos p a i).ne'
    have hs := (meanSurvival_pos (meanCondHead p a i).pos (meanCondHead p a i).summable (a i)).ne'
    rw [meanCondMass_eq_hazard_mul_survival, Real.log_mul hh hs, meanLogHazard,
      Real.log_div hh (hk i).ne', meanCondLogSurvival, meanSurvivalLog]
    ring
  simp only [h0, h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem meanEntropy_chain {n : ℕ} {p : MeanLaw (Fin n → ℕ)}
    {lo hi k : Fin n → ℝ} {A : ℝ} (h : p.HasRatios lo hi A)
    (hlo : ∀ i, 0 < lo i) (hlo' : ∀ i, lo i < 1) (hhi : ∀ i, 0 ≤ hi i)
    (hhi' : ∀ i, hi i < 1) (hA : 0 < A) (hk : ∀ i, 0 < k i)
    (hent : p.Integrable (fun a => -Real.log (p.mass a))) :
    meanJointEntropy p + (∑ i, Real.log (k i)) + (∑ i, p.expect (fun a => meanLogHazard p k a i)) =
      ∑ i, p.expect (fun a => meanCondLogSurvival p a i) := by
  have hI (i : Fin n) := meanLogHazard_integrable h i (hlo i).le (hlo' i) (hhi i) (hhi' i) hA (hk i)
  have hS (i : Fin n) := (meanCondLogSurvival_expect h i (hlo i) (hlo' i) (hhi i) (hhi' i) hA).1
  have hEq := congrArg p.expect (funext (meanEntropy_pointwise p k hk))
  rw [MeanLaw.expect_add
    (MeanLaw.integrable_add hent (p.integrable_const _)) (MeanLaw.integrable_sum hI),
    MeanLaw.expect_add hent (p.integrable_const _), p.expect_const, MeanLaw.expect_sum hI,
    MeanLaw.expect_sum hS] at hEq
  exact hEq

theorem meanEntropy_center_limit {L : Type*} {l : Filter L} {n : ℕ}
    (p : L → MeanLaw (Fin n → ℕ)) (lo hi k : L → Fin n → ℝ) (A : L → ℝ)
    (h : ∀ᶠ t in l, (p t).HasRatios (lo t) (hi t) (A t) ∧
      (∀ i, 0 < lo t i ∧ lo t i < 1 ∧ 0 ≤ hi t i ∧ hi t i < 1 ∧ 0 < k t i) ∧
      0 < A t ∧ (p t).Integrable (fun a => -Real.log ((p t).mass a)))
    (hlo : ∀ i, Tendsto (fun t => lo t i) l (𝓝 1))
    (hent : Tendsto (fun t => meanJointEntropy (p t) + ∑ i, Real.log (k t i)) l (𝓝 (n : ℝ))) :
    Tendsto (fun t => ∑ i, (p t).expect (fun a => meanLogHazard (p t) (k t) a i)) l (𝓝 0) := by
  have hσ : Tendsto
      (fun t => ∑ i, (p t).expect (fun a => meanCondLogSurvival (p t) a i)) l (𝓝 (n : ℝ)) := by
    have hl : Tendsto (fun t => ∑ i, lo t i) l (𝓝 (n : ℝ)) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => hlo i)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [h] with t ht
      exact Finset.sum_le_sum (fun i _ =>
        (meanCondLogSurvival_expect ht.1 i (ht.2.1 i).1 (ht.2.1 i).2.1 (ht.2.1 i).2.2.1
          (ht.2.1 i).2.2.2.1 ht.2.2.1).2.1)
    · filter_upwards [h] with t ht
      have hS : (∑ i, (p t).expect (fun a => meanCondLogSurvival (p t) a i)) ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => (meanCondLogSurvival_expect ht.1 i (ht.2.1 i).1
          (ht.2.1 i).2.1 (ht.2.1 i).2.2.1 (ht.2.1 i).2.2.2.1 ht.2.2.1).2.2)
      simpa using hS
  have ht := hσ.sub hent
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [h] with t ht
  have he := meanEntropy_chain ht.1 (fun i => (ht.2.1 i).1) (fun i => (ht.2.1 i).2.1)
    (fun i => (ht.2.1 i).2.2.1) (fun i => (ht.2.1 i).2.2.2.1) ht.2.2.1
    (fun i => (ht.2.1 i).2.2.2.2) ht.2.2.2
  linarith

end

end PiClose

