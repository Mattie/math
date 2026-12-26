import WeightsTests

open Finset Filter Real PiExchange
open scoped Topology

namespace PiClose

noncomputable section

namespace MixedWeights

variable {m : ℕ} {a d D : ℝ} {x : MixedTuple m a d D} {W : MixedWeights x}

theorem GapAt.eventually {c : ℝ} (h : W.GapAt c) : ∀ᶠ r in 𝓝 c, W.GapAt r := by
  have hpos : ∀ᶠ r : ℝ in 𝓝 c, 0 < r := eventually_gt_nhds h.pos
  have hratio : ∀ᶠ r : ℝ in 𝓝 c, ∀ i, 1 < r * (W.u i : ℝ) := eventually_all.2 fun i =>
    (continuous_id.mul continuous_const).continuousAt.eventually_const_lt (h.ratio i)
  have hgap : ∀ᶠ r : ℝ in 𝓝 c, ∀ i j, i < j →
      r * (W.u i : ℝ) * (W.xCast i : ℝ) < (W.xCast j : ℝ) := by
    apply eventually_all.2
    intro i
    apply eventually_all.2
    intro j
    by_cases hij : i < j
    · exact (((continuous_id.mul continuous_const).mul continuous_const).continuousAt.eventually_lt_const
        (h.gap i j hij)).mono (fun _ hr _ => hr)
    · exact Eventually.of_forall (fun _ h' => (hij h').elim)
  have hvol : ∀ᶠ r : ℝ in 𝓝 c, ((m : ℝ)+1) * W.K < r^m * (W.U : ℝ) :=
    ((continuous_id.pow m).mul continuous_const).continuousAt.eventually_const_lt h.volume
  filter_upwards [hpos, hratio, hgap, hvol] with r hp hr hg hv
  exact ⟨hp, hr, hg, hv⟩

theorem FullAt.eventually {w : ℚ} {c : ℝ} (h : W.FullAt w c) : ∀ᶠ r in 𝓝 c, W.FullAt w r := by
  have hfirst : ∀ᶠ r : ℝ in 𝓝 c, ∀ i, r * (W.κ : ℝ) < (W.xCast i : ℝ) :=
    eventually_all.2 fun i =>
      (continuous_id.mul continuous_const).continuousAt.eventually_lt_const (h.first i)
  have hvol : ∀ᶠ r : ℝ in 𝓝 c, ((m : ℝ)+1)^2 * W.K * ((w : ℝ) / W.κ) <
      r^(m+1) * (W.U : ℝ) :=
    ((continuous_id.pow (m+1)).mul continuous_const).continuousAt.eventually_const_lt h.volume
  filter_upwards [hfirst, hvol] with r hf hv
  exact ⟨h.w_pos, h.κ_pos, hf, hv⟩

theorem xCast_pos (W : MixedWeights x) (i : Fin m) : 0 < W.xCast i := by
  have h : (1 : ℝ) < (x.q i : ℝ) := by exact_mod_cast (show 1 < x.q i from x.den i)
  have hw : 0 < (W.xCast i : ℝ) := by
    rw [xCast_real, weight]
    exact_mod_cast Nat.ceil_pos.2 (log_pos h)
  exact_mod_cast hw

theorem GapAt.productGap {r : ℚ} (h : W.GapAt (r : ℝ)) :
    ProductGap m W.K W.xCast W.u r := by
  refine ⟨by exact_mod_cast h.pos, W.xCast_pos, fun i => ?_, ?_, ?_⟩
  · exact_mod_cast h.ratio i
  · intro _ j k _ hk
    have hjk : j < k := by change j.val < k.val; omega
    exact_mod_cast (h.gap j k hjk).le
  · have hv := h.volume
    rw [← Nat.cast_succ] at hv
    unfold U at hv
    exact_mod_cast hv

theorem FullAt.productFullVolume {w r : ℚ} (h : W.FullAt w (r : ℝ)) :
    ProductFullVolume m W.K W.xCast W.u w W.κ r := by
  refine ⟨h.w_pos, by exact_mod_cast h.κ_pos, fun i _ => ?_, ?_⟩
  · exact_mod_cast (h.first i).le
  · have hv := h.volume
    rw [← Nat.cast_succ] at hv
    unfold U at hv
    exact_mod_cast hv

private theorem rational_below {p : ℝ → Prop} {c b : ℝ}
    (h : ∀ᶠ r in 𝓝 c, p r) (hb : b < c) :
    ∃ r : ℚ, b < (r : ℝ) ∧ (r : ℝ) < c ∧ p r := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨r, hlow, hhi⟩ := exists_rat_btwn (max_lt hb (by linarith : c-δ < c))
  refine ⟨r, (le_max_left _ _).trans_lt hlow, hhi, hnear ?_⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hhi.le)]
  linarith [(le_max_right b (c-δ)).trans_lt hlow]

private theorem rational_above {p : ℝ → Prop} {c b : ℝ}
    (h : ∀ᶠ r in 𝓝 c, p r) (hb : c < b) :
    ∃ r : ℚ, c < (r : ℝ) ∧ (r : ℝ) < b ∧ p r := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨r, hlow, hhi⟩ := exists_rat_btwn (lt_min hb (by linarith : c < c+δ))
  refine ⟨r, hlow, hhi.trans_le (min_le_left _ _), hnear ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlow.le)]
  linarith [hhi.trans_le (min_le_right b (c+δ))]

theorem GapAt.exists_below {c b : ℝ} (h : W.GapAt c) (hb : b < c) :
    ∃ r : ℚ, b < (r : ℝ) ∧ (r : ℝ) < c ∧ ProductGap m W.K W.xCast W.u r := by
  obtain ⟨r, hbr, hrc, hr⟩ := rational_below h.eventually hb
  exact ⟨r, hbr, hrc, hr.productGap⟩

theorem GapAt.exists_above {c b : ℝ} (h : W.GapAt c) (hb : c < b) :
    ∃ r : ℚ, c < (r : ℝ) ∧ (r : ℝ) < b ∧ ProductGap m W.K W.xCast W.u r := by
  obtain ⟨r, hcr, hrb, hr⟩ := rational_above h.eventually hb
  exact ⟨r, hcr, hrb, hr.productGap⟩

theorem FullAt.exists_below {w : ℚ} {c b : ℝ} (h : W.FullAt w c)
    (hg : W.GapAt c) (hb : b < c) :
    ∃ r : ℚ, b < (r : ℝ) ∧ (r : ℝ) < c ∧ ProductGap m W.K W.xCast W.u r ∧
      ProductFullVolume m W.K W.xCast W.u w W.κ r := by
  obtain ⟨r, hbr, hrc, hrg, hrf⟩ := rational_below (hg.eventually.and h.eventually) hb
  exact ⟨r, hbr, hrc, hrg.productGap, hrf.productFullVolume⟩

theorem FullAt.exists_above {w : ℚ} {c b : ℝ} (h : W.FullAt w c)
    (hg : W.GapAt c) (hb : c < b) :
    ∃ r : ℚ, c < (r : ℝ) ∧ (r : ℝ) < b ∧ ProductGap m W.K W.xCast W.u r ∧
      ProductFullVolume m W.K W.xCast W.u w W.κ r := by
  obtain ⟨r, hcr, hrb, hrg, hrf⟩ := rational_above (hg.eventually.and h.eventually) hb
  exact ⟨r, hcr, hrb, hrg.productGap, hrf.productFullVolume⟩

theorem log_w₀_div_κ (W : MixedWeights x) (ha : 0 ≤ a) (hS : 0 < W.S) :
    log ((W.w₀ : ℝ) / W.κ) = W.S - log W.K := by
  have hκ : (W.κ : ℝ) ≠ 0 := by exact_mod_cast (W.κ_pos hS).ne'
  have hK : (W.K : ℝ) ≠ 0 := by exact_mod_cast (W.K_pos ha).ne'
  have h : (W.w₀ : ℝ) / W.κ = exp W.S / W.K := by
    unfold w₀
    push_cast
    rw [W.U_real]
    field_simp
  rw [h, log_div (exp_ne_zero _) hK, log_exp]

theorem cFullLog_κ (W : MixedWeights x) (hm : 0 < m) (hS : 0 < W.S) :
    W.cFullLog (W.κ : ℚ) = (m : ℝ) / ((m : ℝ)+1) * W.cOrdLog := by
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hκ : (W.κ : ℝ) ≠ 0 := by exact_mod_cast (W.κ_pos hS).ne'
  unfold cFullLog cOrdLog
  push_cast
  rw [div_self hκ, log_one, add_zero]
  field_simp

theorem cFullLog_w₀ (W : MixedWeights x) (ha : 0 ≤ a) (hS : 0 < W.S) :
    W.cFullLog W.w₀ = 3 * log ((m : ℝ)+1) / ((m : ℝ)+1) := by
  rw [cFullLog, W.log_w₀_div_κ ha hS]
  congr 1
  ring

def direction (x : MixedTuple m a d D) (i : Fin m) : ℂ :=
  2 * Complex.I * (x.p i : ℂ) / (x.q i : ℂ)

theorem direction_ne_zero (x : MixedTuple m a d D) (i : Fin m) :
    direction x i ≠ 0 := by
  unfold direction
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast x.num i))
    (by exact_mod_cast (show x.q i ≠ 0 from (show 0 < x.q i from (by norm_num : 0 < 2).trans_le (x.den i)).ne'))

/-- Apply the ordinary product result at any requested precision below the real slope. -/
theorem GapAt.interpolation_below {c b : ℝ} (h : W.GapAt c) (hb : b < c)
    (ho : OrdinaryProductInterpolation) (hm : 0 < m) (hK : 0 < W.K) :
    ∃ r : ℚ, b < (r : ℝ) ∧ (r : ℝ) < c ∧
      WeightedJetInterpolation W.xCast (fun i => W.u i * W.xCast i) r
        (ordinaryJetCoeff (K := W.K) (direction x)) := by
  obtain ⟨r, hl, hu, hr⟩ := h.exists_below hb
  exact ⟨r, hl, hu, ho hm hK _ (direction_ne_zero x) _ _ _ hr⟩

/-- Apply the full product result at any requested precision below the real slope. -/
theorem FullAt.interpolation_below {w : ℚ} {c b : ℝ} (h : W.FullAt w c) (hg : W.GapAt c)
    (hb : b < c) (hf : FullProductInterpolation) (hm : 0 < m) (hK : 0 < W.K) :
    ∃ r : ℚ, b < (r : ℝ) ∧ (r : ℝ) < c ∧
      WeightedJetInterpolation (Fin.cases w W.xCast) (Fin.cases (W.κ : ℚ) (fun i => W.u i * W.xCast i))
        r (fullJetCoeff (K := W.K) (direction x)) := by
  obtain ⟨r, hl, hu, hG, hF⟩ := h.exists_below hg hb
  exact ⟨r, hl, hu, hf hm hK _ (direction_ne_zero x) _ _ _ _ _ hG hF⟩
end MixedWeights

end

end PiClose

#print axioms PiClose.MixedWeights.GapAt.exists_below
#print axioms PiClose.MixedWeights.FullAt.exists_below
#print axioms PiClose.MixedWeights.FullAt.exists_above
#print axioms PiClose.MixedWeights.cFullLog_w₀
#print axioms PiClose.MixedWeights.FullAt.interpolation_below
