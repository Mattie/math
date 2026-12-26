import PrefixModel

open Finset Filter
open scoped Topology
open PiMixedExponents

namespace PiClose

noncomputable section

def prefixMixed {n : ℕ} (a : ℝ) (l s : Fin n → ℝ) : ℝ :=
  a * mean s * (mean l - (1-a) * mean s) - variance (fun i => l i - s i) / 2

private theorem mean_mul_left {n : ℕ} (c : ℝ) (f : Fin n → ℝ) :
    mean (fun i => c * f i) = c * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

private theorem mean_sub_const {n : ℕ} (hn : n ≠ 0) (f : Fin n → ℝ) (c : ℝ) :
    mean (fun i => f i - c) = mean f - c := by
  simp only [mean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sub_div]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [mul_comm (n : ℝ) c, mul_div_cancel_right₀ _ hnr]

private theorem variance_mul_left {n : ℕ} (c : ℝ) (f : Fin n → ℝ) :
    variance (fun i => c * f i) = c^2 * variance f := by
  unfold variance
  rw [mean_mul_left c f, ← mean_mul_left (c^2) (fun i => (f i - mean f)^2)]
  congr 1
  funext i
  ring

private theorem model_weight_mean {n : ℕ} (hn : n ≠ 0) {L : ℝ} (hL : 5/3 ≤ L) :
    mean (fun i : Fin n => 1 + max (prefixCap n L i - 5/3) 0) = prefixWeightMean L n := by
  have heq (i : Fin n) : 1 + max (prefixCap n L i - 5/3) 0 =
      prefixCap n L i - (prefixCap n (5/3) i - 1) := by
    have h := (model_weights (prefixModel n i) L (sqrt_model_floor i) hL).2.2.2
    change prefixCap n L i - (1 + max (prefixCap n L i - 5/3) 0) =
      prefixCap n (5/3) i - 1 at h
    linarith
  simp_rw [heq]
  simp only [prefixWeightMean, prefixCapMean]
  rw [show mean (fun i : Fin n => prefixCap n L i - (prefixCap n (5/3) i - 1)) =
      mean (fun i : Fin n => (prefixCap n L i - prefixCap n (5/3) i) - (-1)) by
    congr 1
    funext i
    ring, mean_sub_const hn]
  simp only [mean, sum_sub_distrib, sub_div, sub_neg_eq_add]

private theorem model_difference_variance {n : ℕ} (hn : n ≠ 0) :
    variance (fun i : Fin n => prefixCap n (5/3) i - 1) = prefixDiffVariance n := by
  unfold variance
  rw [mean_sub_const hn]
  simp only [sub_sub_sub_cancel_right]
  exact variance_identity hn _

private theorem prefixModel_eventually {γ : ℝ} (hγ : gammaSq < γ^2) :
    ∃ L ε : ℝ, 5/3 < L ∧ 0 < ε ∧
      ∀ᶠ n : ℕ in atTop,
        (5/8) * prefixWeightMean L n < 1 ∧ Real.log 4 + ε < γ^2 * prefixBracket L n := by
  obtain ⟨L, hL, hgap⟩ := exists_cap hγ
  let ε := (γ^2 * modelBracket (1/L) - Real.log 4) / 2
  have hLp : 0 < L := by linarith
  refine ⟨L, ε, hL, by dsimp [ε]; linarith, ?_⟩
  have hs := (prefixWeightMean_tendsto (L := L) (by linarith)).const_mul (5/8)
  have hb := (prefixBracket_tendsto (L := L) (by linarith)).const_mul (γ^2)
  have hslim : (5/8) * (8/5 - 1/L) < 1 := by linarith [one_div_pos.2 hLp]
  have hblim : Real.log 4 + ε < γ^2 * modelBracket (1/L) := by dsimp [ε]; linarith
  exact (hs.eventually_lt_const hslim).and (hb.eventually_const_lt hblim)

/-- A maximizing prefix above the threshold provides a normalized mixed witness.
The margin is uniform in the prefix height (F). -/
theorem prefix_witness {γ γ' : ℝ} (hγp : 0 < γ) (hγ : gammaSq < γ^2) (hγ' : γ < γ') :
    ∃ D ε : ℝ, γ < D ∧ 0 < ε ∧ ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
    ∀ {F : ℝ}, 2 * γ' ≤ F → ∀ {g : ℕ → ℝ}, AntitoneOn g (Set.Iio n) →
    (∀ k ≤ n, ∑ i ∈ range k, g i ≤ F * Real.sqrt k) →
    (∑ i ∈ range n, g i = F * Real.sqrt n) →
    ∃ l s : Fin n → ℝ,
      (∀ i, γ ≤ s i ∧ s i ≤ l i ∧ l i ≤ D ∧ l i + (γ'-γ) ≤ Real.sqrt n * g i.val) ∧
      (5/8) * mean s ≤ γ ∧ Real.log 4 + ε < prefixMixed (3/8) l s := by
  obtain ⟨L, ε, hL, hε, hlarge⟩ := prefixModel_eventually hγ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  refine ⟨γ*L, ε, (lt_mul_iff_one_lt_right hγp).2 (by linarith), hε, max N 1, ?_⟩
  intro n hn F hF g hg hp heq
  have hn0 : n ≠ 0 := by omega
  have hFp : 0 < F := by linarith
  obtain ⟨P, hP, hr, hc, hPh, hb⟩ := sqrt_model_transport hFp hg hp heq
  let u := prefixCap n L
  let v : Fin n → ℝ := fun i => 1 + max (u i - 5/3) 0
  let l : Fin n → ℝ := fun i => γ * transport P u i
  let s : Fin n → ℝ := fun i => γ * transport P v i
  obtain ⟨horder, humean, hvmean, hvar⟩ :=
    mixed_transport hn0 hP hr hc (h := prefixModel n) sqrt_model_floor hL.le
  change (∀ i, 1 ≤ transport P v i ∧ transport P v i ≤ transport P u i ∧
    transport P u i ≤ transport P (prefixModel n) i) at horder
  have hu (i : Fin n) : transport P u i ≤ L := by
    have h := transport_mono hP (fun j => min_le_right (prefixModel n j) L) i
    rwa [transport_const hr] at h
  have hmul (i : Fin n) : (F/2) * transport P (prefixModel n) i = Real.sqrt n * g i.val := by
    change transport P (prefixModel n) = (fun i => (2 * Real.sqrt n / F) * g i.val) at hPh
    rw [hPh]
    field_simp
  have hfloor (i : Fin n) : 1 ≤ transport P (prefixModel n) i :=
    (horder i).1.trans ((horder i).2.1.trans (horder i).2.2)
  obtain ⟨hmean, hbracket⟩ := hN n ((le_max_left _ _).trans hn)
  change mean (transport P u) = mean u at humean
  change mean (transport P v) = mean v at hvmean
  have hlmean : mean l = γ * prefixCapMean L n := by
    rw [show mean l = γ * mean (transport P u) from mean_mul_left _ _, humean]
    rfl
  have hsmean : mean s = γ * prefixWeightMean L n := by
    rw [show mean s = γ * mean (transport P v) from mean_mul_left _ _, hvmean]
    exact congrArg (γ * ·) (model_weight_mean hn0 hL.le)
  have hvariance : variance (fun i => l i - s i) ≤ γ^2 * prefixDiffVariance n := by
    have hvar' : variance (fun i => transport P u i - transport P v i) ≤
        variance (fun i => prefixCap n (5/3) i - 1) := hvar
    rw [model_difference_variance hn0] at hvar'
    simp only [l, s, ← mul_sub, variance_mul_left]
    exact mul_le_mul_of_nonneg_left hvar' (sq_nonneg γ)
  refine ⟨l, s, ?_, ?_, hbracket.trans_le ?_⟩
  · intro i
    refine ⟨by simpa [s] using mul_le_mul_of_nonneg_left (horder i).1 hγp.le,
      mul_le_mul_of_nonneg_left (horder i).2.1 hγp.le,
      mul_le_mul_of_nonneg_left (hu i) hγp.le, ?_⟩
    calc
      l i + (γ'-γ) ≤ γ * transport P (prefixModel n) i + (γ'-γ) * transport P (prefixModel n) i :=
        add_le_add (mul_le_mul_of_nonneg_left (horder i).2.2 hγp.le)
          (by simpa using mul_le_mul_of_nonneg_left (hfloor i) (sub_nonneg.2 hγ'.le))
      _ = γ' * transport P (prefixModel n) i := by ring
      _ ≤ (F/2) * transport P (prefixModel n) i :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith [hfloor i])
      _ = _ := hmul i
  · rw [hsmean]
    nlinarith [mul_le_mul_of_nonneg_left hmean.le hγp.le]
  · unfold prefixMixed prefixBracket
    rw [hlmean, hsmean]
    nlinarith only [hvariance]

end

end PiClose

#print axioms PiClose.prefix_witness
