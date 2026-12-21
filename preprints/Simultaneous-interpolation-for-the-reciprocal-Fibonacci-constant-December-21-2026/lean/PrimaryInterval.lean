module

public import Density

@[expose] public section

noncomputable section
namespace FibonacciPrimary
open Filter Finset Topology MeasureScout.Density

theorem global_error {A : ℕ → ℝ} {c : ℝ} (hA : asymp A c) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, |A k-c*(k:ℝ)^2| ≤ ε*(k:ℝ)^2+K := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hA ε hε)
  let K := ∑ j ∈ range (N+1), |A j - c*(j:ℝ)^2|
  have hK : 0 ≤ K := sum_nonneg fun j hj => abs_nonneg _
  refine ⟨K,hK,fun k => ?_⟩
  by_cases hk : N < k
  · have h := hN k hk.le
    rw [Real.dist_eq, ratio] at h
    have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hp : 0 < (k:ℝ)^2 := pow_pos hkp _
    have he : (A k / (k:ℝ)^2 - c)*(k:ℝ)^2 = A k - c*(k:ℝ)^2 := by
      rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    have hbound : |A k - c*(k:ℝ)^2| ≤ ε*(k:ℝ)^2 := by
      rw [← he, abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right h.le hp.le
    linarith
  · have hmem : k ∈ range (N+1) := mem_range.mpr (by omega)
    have h := single_le_sum (f := fun j => |A j - c*(j:ℝ)^2|)
      (fun i hi => abs_nonneg _) hmem
    have hnon := mul_nonneg hε.le (sq_nonneg (k:ℝ))
    dsimp [K] at *
    linarith

theorem prefix_uniform {A : ℕ → ℝ} {c : ℝ} (hA : asymp A c)
    {C ε : ℝ} (_hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ C →
      |A ⌊(n:ℝ)*x⌋₊/(n:ℝ)^2 - c*x^2| < ε := by
  let δ := ε/(3*(C^2+1))
  have hδ : 0 < δ := by positivity
  obtain ⟨K,hK,hbound⟩ := global_error hA hδ
  have hz : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hkz : Tendsto (fun n : ℕ => K*(1/(n:ℝ))^2 + 2*C*|c| *(1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using ((hz.pow 2).const_mul K).add (hz.const_mul (2*C*|c|))
  filter_upwards [hkz.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)),
    eventually_gt_atTop (0:ℕ)] with n hn hnpos x hx hxC
  change K*(1/(n:ℝ))^2 + 2*C*|c| *(1/(n:ℝ)) < ε/3 at hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hnpos
  let k := ⌊(n:ℝ)*x⌋₊
  let u := (k:ℝ)/(n:ℝ)
  have hu : 0 ≤ u := by positivity
  have hux : u ≤ x :=
    (div_le_iff₀ hp).mpr (by simpa only [mul_comm x] using Nat.floor_le (mul_nonneg hp.le hx))
  have hstep : x-u ≤ 1/(n:ℝ) := by
    have h := Nat.lt_floor_add_one ((n:ℝ)*x)
    change (n:ℝ)*x < (k:ℝ)+1 at h
    dsimp [u]
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  have hsq : x^2-u^2 ≤ 2*C*(1/(n:ℝ)) := by
    have h := mul_le_mul hstep (show x+u ≤ 2*C by linarith) (by linarith) (by positivity)
    nlinarith
  have hpos : 0 < (n:ℝ)^2 := by positivity
  have herror : |A k/(n:ℝ)^2-c*u^2| ≤ δ*u^2+K*(1/(n:ℝ))^2 := by
    have h := div_le_div_of_nonneg_right (hbound k) hpos.le
    have hu2 : u^2 = (k:ℝ)^2/(n:ℝ)^2 := div_pow _ _ _
    rw [hu2, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hpos]
    simpa only [add_div, div_pow, one_pow, mul_div_assoc, mul_one, mul_one_div] using h
  have hδC : δ*C^2 ≤ ε/3 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 3*(C^2+1) by positivity)]
    nlinarith
  have hdiff : |c*u^2-c*x^2| ≤ 2*C*|c| *(1/(n:ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu hux 2))]
    calc
      _ = |c| *(x^2-u^2) := by ring
      _ ≤ |c| *(2*C*(1/(n:ℝ))) := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ |A k/(n:ℝ)^2-c*u^2| + |c*u^2-c*x^2| := abs_sub_le _ _ _
    _ ≤ δ*u^2 + K*(1/(n:ℝ))^2 + 2*C*|c| *(1/(n:ℝ)) := add_le_add herror hdiff
    _ < ε := by
      have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu (hux.trans hxC) 2) hδ.le
      linarith

end FibonacciPrimary
