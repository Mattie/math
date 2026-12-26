import PrefixFamily

open Finset Filter
open PiMixedExponents

namespace PiClose

noncomputable section

theorem prefix_count_dichotomy {ι : Type*} {f : Filter ι} {size : ι → ℝ}
    {n : ι → ℕ} {g : (t : ι) → Fin (n t) → ℝ} {K G : ℝ}
    (hsize : Tendsto size f atTop) (hK : 0 ≤ K)
    (hG : PrefixFamilyLengths f size n g) (hMix : PrefixFamilyMixed f size n g K)
    (hGp : 0 < G) (hGsq : gammaSq < G^2) :
    ∀ᶠ t in f, 0 < size t ∧
      (size t ≤ 2 * G * Real.sqrt (n t : ℕ) ∨ (size t)^2 ≤ n t) := by
  obtain ⟨J, hJ⟩ := prefix_uniform hsize hK hG hMix hGp hGsq
  filter_upwards [hJ, hG, hsize.eventually (eventually_ge_atTop (max 1 (2 * (J : ℝ))))] with t hj hg ht
  have hT : 0 < size t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  refine ⟨hT, ?_⟩
  by_cases hnt : (n t : ℝ) ≤ (size t)^2
  · left
    have hc : size t ≤ 2 * (n t : ℝ) := by
      rw [← hg.2.2]
      calc
        _ ≤ ∑ _i : Fin (n t), (2 : ℝ) := sum_le_sum fun i _ => (hg.2.1 i).2
        _ = _ := by simp [mul_comm]
    have hnJ : J ≤ n t := by
      exact_mod_cast (show (J : ℝ) ≤ n t by
        have := (le_max_right (1 : ℝ) (2 * (J : ℝ))).trans ht
        linarith)
    simpa [prefixExtend_sum, hg.2.2] using hj (n t) hnJ le_rfl hnt
  · exact Or.inr (le_of_not_ge hnt)

theorem prefix_count {ι : Type*} {f : Filter ι} {size : ι → ℝ}
    {n : ι → ℕ} {g : (t : ι) → Fin (n t) → ℝ} {K G : ℝ}
    (hsize : Tendsto size f atTop) (hK : 0 ≤ K)
    (hG : PrefixFamilyLengths f size n g) (hMix : PrefixFamilyMixed f size n g K)
    (hGp : 0 < G) (hGsq : gammaSq < G^2) :
    ∀ᶠ t in f, (size t)^2 / (4 * G^2) ≤ (n t : ℝ) := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (1 : ℝ)/4 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlog
  have hQ : 0 < Q := by linarith [Q_gt]
  have hconst : (1 : ℝ)/4 ≤ gammaSq := by
    unfold gammaSq
    apply (le_div_iff₀ hQ).2
    unfold Q
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 5/3 by norm_num)]
  have hden : 1 ≤ 4 * G^2 := by linarith
  filter_upwards [prefix_count_dichotomy hsize hK hG hMix hGp hGsq] with t ht
  rcases ht.2 with h | h
  · exact count_of_prefix_bound hGp ht.1.le h
  · exact ((div_le_iff₀ (by positivity : 0 < 4 * G^2)).2 (by
      simpa using mul_le_mul_of_nonneg_left hden (sq_nonneg (size t)))).trans h

theorem prefix_count_above_tenth {ι : Type*} {f : Filter ι} {size : ι → ℝ}
    {n : ι → ℕ} {g : (t : ι) → Fin (n t) → ℝ} {K : ℝ}
    (hsize : Tendsto size f atTop) (hK : 0 ≤ K)
    (hG : PrefixFamilyLengths f size n g) (hMix : PrefixFamilyMixed f size n g K) :
    ∃ c > (1 : ℝ)/10, ∀ᶠ t in f, c * (size t)^2 ≤ (n t : ℝ) := by
  have hmargin := explicit_margin.1
  let v := (gammaSq + 5/2) / 2
  have hv : gammaSq < v := by dsimp [v]; linarith
  have hvp := gammaSq_pos.trans hv
  have hvbound : 4 * v < 10 := by dsimp [v]; linarith
  let G := Real.sqrt v
  have hGp : 0 < G := Real.sqrt_pos.2 hvp
  have hGsq : G^2 = v := Real.sq_sqrt hvp.le
  refine ⟨1 / (4*v), (div_lt_div_iff₀ (by norm_num) (by positivity)).2 (by linarith), ?_⟩
  filter_upwards [prefix_count hsize hK hG hMix hGp (hGsq.symm ▸ hv)] with t ht
  simpa [hGsq, div_eq_mul_inv, mul_comm] using ht

theorem prefix_count_one_tenth {ι : Type*} {f : Filter ι} {size : ι → ℝ}
    {n : ι → ℕ} {g : (t : ι) → Fin (n t) → ℝ} {K : ℝ}
    (hsize : Tendsto size f atTop) (hK : 0 ≤ K)
    (hG : PrefixFamilyLengths f size n g) (hMix : PrefixFamilyMixed f size n g K) :
    ∀ᶠ t in f, (size t)^2 / 10 < (n t : ℝ) := by
  obtain ⟨G, hGp, hGsq, hc⟩ := count_margin
  filter_upwards [prefix_count_dichotomy hsize hK hG hMix hGp hGsq] with t ht
  exact hc (size t) (n t) ht.1 ht.2

end

end PiClose

#print axioms PiClose.prefix_count
#print axioms PiClose.prefix_count_above_tenth
#print axioms PiClose.prefix_count_one_tenth
