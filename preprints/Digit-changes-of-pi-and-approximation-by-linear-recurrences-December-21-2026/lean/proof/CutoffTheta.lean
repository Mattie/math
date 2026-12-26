import CutoffCofinal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Real Set
open scoped Topology

namespace PiClose

noncomputable section

variable {A : Type*}

def cutoffBoltzmann (f : A → ℕ) (L : ℕ) (θ : ℝ) (i : A) : ℝ :=
  exp (-θ * ((f i : ℝ)/L))

def cutoffThermal (f : A → ℕ) (g : A → ℝ) (L : ℕ) (θ : ℝ) : ℝ :=
  (∑' i, g i * cutoffBoltzmann f L θ i) / ∑' i, cutoffBoltzmann f L θ i

private theorem cutoff_logScale_tendsto :
    Tendsto (fun q : ℝ => (1-q)/(-log q)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt log (1 : ℝ) 1 := by simpa using hasDerivAt_log (x := 1) (by norm_num)
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.1 hd).1
  have hi := ht.inv₀ (by norm_num)
  simp only [inv_one] at hi
  apply hi.congr'
  exact Eventually.of_forall fun q => by
    change (slope log 1 q)⁻¹ = (1-q)/(-log q)
    rw [slope_def_field, log_one, sub_zero, inv_div]
    rw [← neg_div_neg_eq (q-1) (log q)]
    congr 1
    ring

private theorem cutoff_theta_tendsto {L : ℕ} (hL : 0 < L) :
    Tendsto (fun q : ℝ => -(L : ℝ)*log q) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have hc : ContinuousAt (fun q : ℝ => -(L : ℝ)*log q) 1 :=
      continuousAt_const.mul (continuousAt_log (by norm_num))
    have ht := hc.continuousWithinAt (s := Iio (1 : ℝ))
    change Tendsto (fun q : ℝ => -(L : ℝ)*log q) (𝓝[<] 1) (𝓝 (-(L : ℝ)*log 1)) at ht
    simpa using ht
  · filter_upwards [(Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))] with q hq
    exact Set.mem_Ioi.2 (mul_pos_of_neg_of_neg (neg_neg_of_pos (show 0 < (L : ℝ) by positivity)) (log_neg hq.1 hq.2))

theorem cutoffBoltzmann_log {L : ℕ} (hL : 0 < L) {q : ℝ} (hq : 0 < q)
    (f : A → ℕ) (i : A) : cutoffBoltzmann f L (-(L : ℝ)*log q) i = q^f i := by
  unfold cutoffBoltzmann
  have he : -(-(L : ℝ)*log q)*((f i : ℝ)/L) = (f i : ℝ)*log q := by
    field_simp
  rw [he, exp_nat_mul, exp_log hq]

theorem cutoffMoment_scaled {L : ℕ} (hL : 0 < L) {q : ℝ} (hq : 0 < q)
    (f : A → ℕ) (g : A → ℝ) :
    cutoffMoment f (fun i => (L : ℝ)*g i) q =
      (L : ℝ)*cutoffThermal f g L (-(L : ℝ)*log q) := by
  unfold cutoffMoment cutoffThermal cutoffZ
  simp_rw [cutoffBoltzmann_log hL hq, mul_assoc, tsum_mul_left, mul_div_assoc]

private theorem cutoffMoment_normalized {L : ℕ} (hL : 0 < L) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (f : A → ℕ) (g : A → ℝ) :
    (1-q)*cutoffMoment f (fun i => (L : ℝ)*g i) q =
      ((1-q)/(-log q)) * ((-(L : ℝ)*log q) * cutoffThermal f g L (-(L : ℝ)*log q)) := by
  rw [cutoffMoment_scaled hL hq]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  field_simp [(log_neg hq hq').ne]

/-- The ordinary Laplace hypotheses stated in the manuscript's `θ`
parameter imply the discrete geometric hypotheses used by cofinal extraction. -/
theorem cutoff_thermal_to_geometric {L : ℕ} (hL : 0 < L)
    (f : A → ℕ) (W : A → ℝ) {m C : ℝ} (hC : 0 ≤ C)
    (hF : Tendsto (fun θ => θ*cutoffThermal f (fun i => (f i : ℝ)/L) L θ) (𝓝[>] (0 : ℝ)) (𝓝 m))
    (hW : ∀ δ > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, θ*cutoffThermal f W L θ ≤ C+δ) :
    Tendsto (fun q => (1-q)*cutoffMoment f (fun i => f i) q) (𝓝[<] (1 : ℝ)) (𝓝 m) ∧
      ∀ δ > 0, ∀ᶠ q : ℝ in 𝓝[<] 1, (1-q)*cutoffMoment f (fun i => (L : ℝ)*W i) q ≤ C+δ := by
  have htp := cutoff_theta_tendsto hL
  have hm := cutoff_logScale_tendsto.mul (hF.comp htp)
  constructor
  · rw [one_mul] at hm
    apply hm.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
    dsimp only [Function.comp_apply]
    rw [← cutoffMoment_normalized hL hq.1 hq.2]
    simp_rw [mul_div_cancel₀ _ (by positivity : (L : ℝ) ≠ 0)]
  · intro δ hδ
    have hb : 0 < C+δ/2 := by linarith
    have hc : 1 < (C+δ)/(C+δ/2) := (lt_div_iff₀ hb).2 (by linarith)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
      cutoff_logScale_tendsto.eventually_lt_const hc, htp.eventually (hW (δ/2) (half_pos hδ))] with q hq hqa hqw
    have hqn : 0 ≤ (1-q)/(-log q) := div_nonneg (sub_nonneg.2 hq.2.le) (neg_nonneg.2 (log_neg hq.1 hq.2).le)
    rw [cutoffMoment_normalized hL hq.1 hq.2]
    have h₁ := mul_le_mul_of_nonneg_left hqw hqn
    have h₂ := mul_le_mul_of_nonneg_right hqa.le hb.le
    exact h₁.trans (h₂.trans (by rw [div_mul_cancel₀ _ hb.ne']))

theorem cutoff_cofinal_thermal [Nonempty A] {f : A → ℕ} {W : A → ℝ} {G : ℕ → ℝ}
    {L k : ℕ} {m C ε : ℝ}
    (hL : 0 < L) (hk : 0 < k) (hm : 0 ≤ m) (hC : 0 ≤ C) (hε : 0 < ε)
    (hW : ∀ i, 0 ≤ W i)
    (hs : ∀ θ : ℝ, 0 < θ →
      Summable (cutoffBoltzmann f L θ) ∧
      Summable (fun i => W i*cutoffBoltzmann f L θ i) ∧
      Summable (fun i => ((f i : ℝ)/L)*cutoffBoltzmann f L θ i))
    (hF : Tendsto (fun θ => θ*cutoffThermal f (fun i => (f i : ℝ)/L) L θ) (𝓝[>] (0 : ℝ)) (𝓝 m))
    (hM : ∀ δ > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, θ*cutoffThermal f W L θ ≤ C+δ)
    (htrial : ∀ n, cutoffDen f k n * G n ≤ cutoffCost f (fun i => (L : ℝ)*W i) k n) :
    ∃ᶠ n : ℕ in atTop, G n ≤ (1+C)/(m+2)+ε := by
  obtain ⟨hFg, hMg⟩ := cutoff_thermal_to_geometric hL f W hC hF hM
  have hv (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
      Summable (fun i => q^f i) ∧
      Summable (fun i => ((L : ℝ)*W i)*q^f i) ∧
      Summable (fun i => (f i : ℝ)*q^f i) := by
    obtain ⟨h0, hw, hf⟩ :=
      hs (-(L : ℝ)*log q)
        (mul_pos_of_neg_of_neg (neg_neg_of_pos (show 0 < (L : ℝ) by positivity)) (log_neg hq hq'))
    have hu : ∀ i, (L : ℝ)*((f i : ℝ)/L) = (f i : ℝ) := by
      intro i
      rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [← cutoffBoltzmann_log hL hq f] using h0
    · simpa only [← mul_assoc, cutoffBoltzmann_log hL hq f] using hw.mul_left (L : ℝ)
    · simpa only [← mul_assoc, cutoffBoltzmann_log hL hq f, hu] using hf.mul_left (L : ℝ)
  exact cutoff_cofinal_degree hk hm hC hε (fun i => mul_nonneg (by positivity) (hW i))
    (fun q hq hq' => (hv q hq hq').1) (fun q hq hq' => (hv q hq hq').2)
    hFg hMg htrial
end

end PiClose

#print axioms PiClose.cutoff_thermal_to_geometric
#print axioms PiClose.cutoff_cofinal_thermal
