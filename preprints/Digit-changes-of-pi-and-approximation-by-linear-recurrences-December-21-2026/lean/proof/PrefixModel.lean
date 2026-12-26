import PrefixTransport
import ModelMoments

open Finset Filter
open scoped Topology
open PiMixedExponents

namespace PiClose

noncomputable section

def prefixModel (n : ℕ) (i : Fin n) : ℝ :=
  2 * Real.sqrt n * (Real.sqrt ((i.val : ℝ) + 1) - Real.sqrt i.val)

def prefixCap (n : ℕ) (z : ℝ) (i : Fin n) : ℝ := min (prefixModel n i) z

def prefixCapMean (z : ℝ) (n : ℕ) : ℝ := mean (prefixCap n z)

def prefixCapSecond (z : ℝ) (n : ℕ) : ℝ := mean (fun i => prefixCap n z i ^ 2)

theorem prefixCapMean_error {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 1 ≤ z) :
    |prefixCapMean z n - (2 - 1/z)| ≤ (z-1) / n := by
  unfold prefixCapMean mean prefixCap prefixModel
  simpa only [← Fin.sum_univ_eq_sum_range (fun i : ℕ => min (2 * Real.sqrt n *
    (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i)) z)] using discrete_capped_mean hn hz

theorem prefixCapSecond_error {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 1 ≤ z) :
    |prefixCapSecond z n - (1 + 2 * Real.log z)| ≤ (z^2-1) / n := by
  unfold prefixCapSecond mean prefixCap prefixModel
  simpa only [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (min (2 * Real.sqrt n *
    (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i)) z)^2)] using discrete_capped_second_moment hn hz

theorem prefix_tendsto_of_error {f : ℕ → ℝ} {c K : ℝ}
    (h : ∀ n > 0, |f n - c| ≤ K / n) : Tendsto f atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (K / ε))
  refine ⟨N, fun n hn => ?_⟩
  have hnp : 0 < (n : ℝ) := (le_max_left _ _).trans_lt (hN.trans_le (by exact_mod_cast hn))
  have hlt : K / ε < (n : ℝ) := (le_max_right _ _).trans_lt (hN.trans_le (by exact_mod_cast hn))
  rw [Real.dist_eq]
  exact (h n (by exact_mod_cast hnp)).trans_lt
    ((div_lt_iff₀ hnp).2 (by linarith [(div_lt_iff₀ hε).1 hlt]))

theorem prefixCapMean_tendsto {z : ℝ} (hz : 1 ≤ z) :
    Tendsto (prefixCapMean z) atTop (𝓝 (2 - 1/z)) :=
  prefix_tendsto_of_error fun _ hn => prefixCapMean_error hn hz

theorem prefixCapSecond_tendsto {z : ℝ} (hz : 1 ≤ z) :
    Tendsto (prefixCapSecond z) atTop (𝓝 (1 + 2 * Real.log z)) :=
  prefix_tendsto_of_error fun _ hn => prefixCapSecond_error hn hz

def prefixWeightMean (L : ℝ) (n : ℕ) : ℝ :=
  prefixCapMean L n - prefixCapMean (5/3) n + 1

def prefixDiffVariance (n : ℕ) : ℝ :=
  prefixCapSecond (5/3) n - prefixCapMean (5/3) n ^ 2

def prefixBracket (L : ℝ) (n : ℕ) : ℝ :=
  (3/8) * prefixWeightMean L n * (prefixCapMean L n - (5/8) * prefixWeightMean L n) -
    prefixDiffVariance n / 2

theorem prefixWeightMean_tendsto {L : ℝ} (hL : 1 ≤ L) :
    Tendsto (prefixWeightMean L) atTop (𝓝 (8/5 - 1/L)) := by
  unfold prefixWeightMean
  convert ((prefixCapMean_tendsto hL).sub
    (prefixCapMean_tendsto (z := 5/3) (by norm_num))).add_const 1 using 1
  norm_num
  ring

theorem prefixDiffVariance_tendsto :
    Tendsto prefixDiffVariance atTop (𝓝 (1 + 2 * Real.log (5/3) - (7/5)^2)) := by
  unfold prefixDiffVariance
  convert (prefixCapSecond_tendsto (z := 5/3) (by norm_num : (1 : ℝ) ≤ 5/3)).sub
    ((prefixCapMean_tendsto (z := 5/3) (by norm_num)).pow 2) using 1
  norm_num

theorem prefixBracket_tendsto {L : ℝ} (hL : 1 ≤ L) :
    Tendsto (prefixBracket L) atTop (𝓝 (modelBracket (1/L))) := by
  have hs := prefixWeightMean_tendsto hL
  have hl := prefixCapMean_tendsto hL
  exact ((hs.const_mul (3/8)).mul (hl.sub (hs.const_mul (5/8)))).sub
    (prefixDiffVariance_tendsto.div_const 2)

end

end PiClose
