import OAI.NumberTheory.PiExponent.Polynomials.SimplexRational
import OAI.NumberTheory.PiExponent.Polynomials.SimplexUnweighted

open scoped BigOperators Topology
open Filter OAI.PiExponent

namespace PiClose

noncomputable def simplexDensity {d : ℕ} (w : Fin d → ℝ) : ℝ :=
  1 / ((d.factorial : ℝ) * ∏ i, w i)

theorem simplexDensity_pos {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) :
    0 < simplexDensity w := by
  unfold simplexDensity
  exact one_div_pos.mpr (mul_pos (by positivity) (Finset.prod_pos (fun i _ => hw i)))

private theorem simplexDensity_continuousAt {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) :
    ContinuousAt simplexDensity w := by
  unfold simplexDensity
  have hprod : Continuous (fun x : Fin d → ℝ => ∏ i, x i) :=
    continuous_finsetProd _ (fun i _ => continuous_apply i)
  apply continuousAt_const.div (continuous_const.mul hprod).continuousAt
  exact (mul_pos (by positivity) (Finset.prod_pos (fun i _ => hw i))).ne'

private theorem strictSimplex_mono_weights {d : ℕ} {u v : Fin d → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (huv : ∀ i, u i ≤ v i) (H : ℝ) :
    strictWeightedSimplex v H ⊆ strictWeightedSimplex u H := by
  intro a ha
  apply (mem_strictWeightedSimplex hu).mpr
  refine lt_of_le_of_lt ?_ ((mem_strictWeightedSimplex hv).mp ha)
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (huv i) (Nat.cast_nonneg _))

theorem tendsto_strictSimplex {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) :
    Tendsto (fun H : ℝ => ((strictWeightedSimplex w H).card : ℝ) / H ^ d)
      atTop (𝓝 (simplexDensity w)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp (simplexDensity_continuousAt w hw)
    (ε / 2) (by positivity)
  have hlo (i : Fin d) : max 0 (w i - δ) < w i := by
    exact max_lt (hw i) (by linarith)
  have hhi (i : Fin d) : w i < w i + δ := by linarith
  choose u hu1 hu2 using fun i => exists_rat_btwn (hlo i)
  choose v hv1 hv2 using fun i => exists_rat_btwn (hhi i)
  have hu (i : Fin d) : 0 < u i := by
    exact_mod_cast (le_max_left (0 : ℝ) (w i - δ)).trans_lt (hu1 i)
  have hv (i : Fin d) : 0 < v i := by
    exact_mod_cast (hw i).trans (hv1 i)
  have hud : dist (fun i => (u i : ℝ)) w < δ := by
    apply (dist_pi_lt_iff hd).2
    intro i
    rw [Real.dist_eq]
    apply abs_lt.2
    constructor
    · linarith [le_max_right 0 (w i - δ), hu1 i]
    · linarith [hu2 i]
  have hvd : dist (fun i => (v i : ℝ)) w < δ := by
    apply (dist_pi_lt_iff hd).2
    intro i
    rw [Real.dist_eq]
    apply abs_lt.2
    constructor <;> linarith [hv1 i, hv2 i]
  have huc := hδ hud
  have hvc := hδ hvd
  have hulim := Metric.tendsto_nhds.mp (tendsto_card_strictWeightedSimplex_rational u hu)
    (ε / 2) (by positivity)
  have hvlim := Metric.tendsto_nhds.mp (tendsto_card_strictWeightedSimplex_rational v hv)
    (ε / 2) (by positivity)
  filter_upwards [hulim, hvlim, eventually_ge_atTop (0 : ℝ)] with H hU hV hH
  have hle := div_le_div_of_nonneg_right
    (show (((strictWeightedSimplex w H).card : ℕ) : ℝ) ≤
        ((strictWeightedSimplex (fun i => (u i : ℝ)) H).card : ℝ) by
      exact_mod_cast Finset.card_le_card (strictSimplex_mono_weights
        (fun i => by exact_mod_cast hu i) hw (fun i => (hu2 i).le) H))
    (pow_nonneg hH d)
  have hge := div_le_div_of_nonneg_right
    (show (((strictWeightedSimplex (fun i => (v i : ℝ)) H).card : ℕ) : ℝ) ≤
        ((strictWeightedSimplex w H).card : ℝ) by
      exact_mod_cast Finset.card_le_card (strictSimplex_mono_weights
        hw (fun i => by exact_mod_cast hv i) (fun i => (hv1 i).le) H))
    (pow_nonneg hH d)
  rw [Real.dist_eq] at hU hV huc hvc ⊢
  change |simplexDensity (fun i => (u i : ℝ)) - simplexDensity w| < ε / 2 at huc
  change |simplexDensity (fun i => (v i : ℝ)) - simplexDensity w| < ε / 2 at hvc
  simp only [simplexDensity] at huc hvc ⊢
  refine abs_lt.mpr ⟨?_, ?_⟩
  · linarith only [hge, (abs_lt.mp hV).1, (abs_lt.mp hvc).1]
  · linarith only [hle, (abs_lt.mp hU).2, (abs_lt.mp huc).2]

theorem tendsto_simplex {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 < w i) :
    Tendsto (fun H : ℝ => ((realWeightedSimplex w H).card : ℝ) / H ^ d)
      atTop (𝓝 (simplexDensity w)) := by
  have hl := tendsto_strictSimplex w hw
  have ha : Tendsto (fun H : ℝ => H + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hr : Tendsto (fun H : ℝ => ((H + 1) / H) ^ d) atTop (𝓝 1) := by
    have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have hs : Tendsto (fun H : ℝ => (1 : ℝ) + H⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hi
    have ht : Tendsto (fun H : ℝ => (H + 1) / H) atTop (𝓝 1) := by
      apply hs.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      field_simp
    simpa using ht.pow d
  have hh : Tendsto (fun H : ℝ => ((strictWeightedSimplex w (H + 1)).card : ℝ) / H ^ d)
      atTop (𝓝 (simplexDensity w)) := by
    have ht := (hl.comp ha).mul hr
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    dsimp only [Function.comp_apply]
    rw [div_pow]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (show realWeightedSimplex w H ⊆
        strictWeightedSimplex w (H + 1) from fun a ha =>
      (mem_strictWeightedSimplex hw).2 (lt_of_le_of_lt
        ((mem_realWeightedSimplex hw).1 ha) (by linarith)))

end PiClose

