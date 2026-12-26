import MeanWeight

namespace PiClose

noncomputable section

open scoped BigOperators Topology
open Set Filter

variable {n K : ℕ} {v w : Fin n → ℚ}
  {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}

/-- Real slopes are allowed while exponents, weights, and cutoffs stay rational. -/
def MeanInterpolation (J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ)
    (v w : Fin n → ℚ) (c : ℝ) : Prop :=
  ∃ B : ℝ, ∀ H : ℚ, 0 ≤ H → ∀ q : JetRows K v H → ℂ, ∃ p,
    (∀ a ∈ p.support, (jetWeight w a : ℝ) ≤ c * (H : ℝ) + B) ∧ meanJetEval J p = q

theorem MeanInterpolation.of_weighted {c : ℚ}
    (h : WeightedJetInterpolation w v c (fun j a p => MvPowerSeries.coeff a (J j p))) :
    MeanInterpolation J v w c := by
  obtain ⟨B, hB⟩ := jetInterpolation_of_weighted h
  refine ⟨B, fun H hH q => ?_⟩
  obtain ⟨p, hp, hq⟩ := hB H hH q
  refine ⟨p, fun a ha => ?_, hq⟩
  exact_mod_cast hp a ha

theorem MeanInterpolation.rational_bound {c : ℝ} {d : ℚ}
    (h : MeanInterpolation J v w c) (hd : c ≤ d) :
    ∃ B : ℚ, ∀ H : ℚ, 0 ≤ H → ∀ q : JetRows K v H → ℂ,
      ∃ p, (∀ a ∈ p.support, jetWeight w a ≤ d * H + B) ∧ meanJetEval J p = q := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨D, hD⟩ := exists_rat_gt B
  refine ⟨D, fun H hH q => ?_⟩
  obtain ⟨p, hp, hq⟩ := hB H hH q
  refine ⟨p, fun a ha => ?_, hq⟩
  have hle : (jetWeight w a : ℝ) ≤ (d : ℝ) * (H : ℝ) + D :=
    (hp a ha).trans (add_le_add (mul_le_mul_of_nonneg_right hd (by exact_mod_cast hH)) hD.le)
  exact_mod_cast hle

theorem MeanCutoffBasis.det_ne_zero {H : ℚ} (b : MeanCutoffBasis J v w H)
    [Fintype (JetRows K v H)] [DecidableEq (JetRows K v H)] :
    b.matrix.det ≠ 0 := by
  have hli : LinearIndependent ℂ b.matrix.col := b.indep.comp b.rowEquiv b.rowEquiv.injective
  have hinj : Function.Injective b.matrix.mulVec := Matrix.mulVec_injective_iff.mpr hli
  rw [← LinearMap.det_toLin', ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
  exact LinearMap.ker_eq_bot.mpr hinj

private theorem jetWeight_nonneg (hv : ∀ i, 0 ≤ v i) (a : Fin n →₀ ℕ) :
    0 ≤ jetWeight v a :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hv i) (Nat.cast_nonneg _))

def meanEmptyBasis {H : ℚ} (hH : H ≤ 0) (hv : ∀ i, 0 ≤ v i) :
    MeanCutoffBasis J v w H where
  columns := ∅
  rowEquiv := by
    haveI : IsEmpty (JetRows K v H) := ⟨fun r =>
      (not_lt_of_ge (hH.trans (jetWeight_nonneg hv r.2.val))) r.2.property⟩
    exact Equiv.equivOfIsEmpty _ _
  indep := by simp
  skip a _ := by
    have h : MeanLeadingRelation J v H a := meanLeadingRelation_of_nonpos hH hv a
    exact (meanLeadingRelation_iff_mem_span_earlier (b := ∅) (fun i _ => by
      have hi : ∀ r : JetRows K v H, False := fun r =>
        (not_lt_of_ge (hH.trans (jetWeight_nonneg hv r.2.val))) r.2.property
      have hz : meanJetColumn (v := v) (H := H) J i = 0 := funext (fun r => (hi r).elim)
      rw [hz]
      exact Submodule.zero_mem _)).mp h

theorem MeanInterpolation.exists_basis {c : ℝ}
    (h : MeanInterpolation J v w c) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    Nonempty (∀ H : ℚ, MeanCutoffBasis J v w H) := by
  classical
  obtain ⟨d, hd⟩ := exists_rat_gt c
  obtain ⟨B, hB⟩ := h.rational_bound hd.le
  refine ⟨fun H => if hh : 0 ≤ H then ?_ else meanEmptyBasis (le_of_not_ge hh) (fun i => (hv i).le)⟩
  let := meanJetRowsFintype (K := K) v hv H
  exact Classical.choose (meanCutoffBasis_of_interpolation hw (hB H hh))

theorem MeanInterpolation.max_degree {c : ℝ} (h : MeanInterpolation J v w c) :
    ∃ B : ℝ, ∀ H : ℚ, 0 ≤ H → ∀ (b : MeanCutoffBasis J v w H) (a : MeanExp w), a ∈ b.columns →
      (jetWeight w a.exponent : ℝ) ≤ c * (H : ℝ) + B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun H hH b a ha => ?_⟩
  by_contra! hlt
  have hrel : MeanLeadingRelation J v H a := by
    obtain ⟨D, hD₀, hD₁⟩ := exists_rat_btwn hlt
    apply meanLeadingRelation_of_interp (B := D)
    · exact_mod_cast hD₁
    · intro q
      obtain ⟨p, hp, hq⟩ := hB H hH q
      exact ⟨p, fun i hi => by exact_mod_cast ((hp i hi).trans hD₀.le), hq⟩
  exact (b.mem_iff a).mp ha hrel

theorem MeanInterpolation.power_bound {L : Type*} {l : Filter L} {H : L → ℚ} {c : ℝ}
    (h : MeanInterpolation J v w c) (b : ∀ T : ℚ, MeanCutoffBasis J v w T)
    (hw : ∀ j, 0 < w j) (hv : ∀ j, 0 < v j) (hc : 0 < c)
    (hK : 0 < K) (hH : Tendsto (fun j => (H j : ℝ)) l atTop)
    (i : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, meanPower (b (H j)) i ≤ c / (n + 1 : ℝ) + ε := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hhi : c < c + ε / 2 * (n + 1 : ℝ) := lt_add_of_pos_right _ (mul_pos (half_pos hε) hn)
  obtain ⟨d, hd₀, hd₁⟩ := exists_rat_btwn hhi
  obtain ⟨B, hB⟩ := h.rational_bound hd₀.le
  have hd : 0 < d := by exact_mod_cast hc.trans hd₀
  filter_upwards [meanPower_eventually_le_basis b hw hv hd hK hH i hB (half_pos hε)] with j hj
  apply hj.trans
  have hx : (d : ℝ) / (n + 1 : ℝ) < (c + ε / 2 * (n + 1 : ℝ)) / (n + 1 : ℝ) :=
    (div_lt_div_iff_of_pos_right hn).mpr hd₁
  have he : (c + ε / 2 * (n + 1 : ℝ)) / (n + 1 : ℝ) = c / (n + 1 : ℝ) + ε / 2 := by
    rw [add_div, mul_div_cancel_right₀ _ hn.ne']
  linarith

end

end PiClose


