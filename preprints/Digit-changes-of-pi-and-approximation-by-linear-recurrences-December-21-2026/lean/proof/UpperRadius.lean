import UpperCollision
import OAI.NumberTheory.PiExponent.Analysis.PeriodAnalytic

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.Collision OAI.PiExponent.AnalyticCollision

namespace PiClose

theorem periodCenter_add_le {K j : ℕ} (hj : j < K) :
    ‖(j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ + 3 / 4 ≤ 8 * (K : ℝ) := by
  have hjK : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
  have hnorm : ‖(j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ =
      (j : ℝ) * (2 * Real.pi) := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm]
  have hm := mul_le_mul_of_nonneg_left
    (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four]) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  linarith

theorem norm_shifted_log_div_le {center t : ℂ} {R B : ℝ} (hR : 0 < R)
    (hc : ‖center‖ + 3 / 4 ≤ B) (ht : ‖t‖ ≤ 1 / 2) :
    ‖(center + Complex.log (1 + t)) / (R : ℂ)‖ ≤ B / R := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  apply div_le_div_of_nonneg_right _ hR.le
  have hlog := Complex.norm_log_one_add_half_le_self ht
  have htri := norm_add_le center (Complex.log (1 + t))
  linarith

theorem translated_radius_bound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (group : ι → κ) (f : κ → ι → ℂ → ℂ)
    (center : ι → ℂ) (ell : ι → ℕ)
    (R : NNReal) (hR : 0 < R) (B : ℝ) (hB : 0 ≤ B) (hBR : 2 * B ≤ (R : ℝ))
    (D : ι → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hf : ∀ a j, Differentiable ℂ (f a j))
    (hfD : ∀ a j z, z ∈ Metric.sphere (0 : ℂ) (R : ℝ) → ‖f a j z‖ ≤ D j)
    (hc : ∀ i, ‖center i‖ + 3 / 4 ≤ B) :
    ‖Matrix.det (fun i j => rowTest (ell i)
        (fun t => f (group i) j (center i + Complex.log (1 + t))))‖ ≤
      (Fintype.card ι).factorial * (∏ j, D j) *
        (2 : ℝ) ^ ((∑ i, ell i) + Fintype.card ι) *
        (2 * B / R) ^ (∑ a, (multiplicity Finset.univ group a).choose 2) := by
  have hp : 0 < (R : ℝ) := by exact_mod_cast hR
  have hq : 2 * B / (R : ℝ) ≤ 1 := (div_le_iff₀ hp).2 (by simpa using hBR)
  let L : ι → ℝ := fun i => (2 : ℝ) ^ ell i
  let T : ι → ℕ → ℂ := fun i d => rowTest (ell i)
    (fun t => ((center i + Complex.log (1 + t)) / (R : ℂ)) ^ d)
  let C : κ → ℕ → ι → ℂ := fun a d j => normalizedTaylorCoeff (f a j) R d
  have h := infinite_split_collision_bound group T C D L (1 / 2) (2 * B / R)
    hD (by norm_num) (by norm_num) (by positivity) hq (fun _ => by positivity)
    (fun a d j => norm_normalizedTaylorCoeff_le hp (hfD a j) d) ?_ _
    (fun i j => hasSum_translated_row (hf (group i) j) hR (hD j) (hfD (group i) j)
      ((hc i).trans (by linarith : B ≤ (R : ℝ) / 2)) (ell i))
  · dsimp [L] at h
    rw [Finset.prod_pow_eq_pow_sum] at h
    rw [pow_add]
    norm_num at h
    convert h using 1
    ring
  · intro i d
    have heq : 2 * B / (R : ℝ) * (1 / 2) = B / R := by ring
    rw [heq]
    apply norm_rowTest_le
    intro t ht
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) (norm_shifted_log_div_le hp (hc i) _)
    simpa only [Metric.mem_sphere, dist_zero_right] using ht.le

theorem norm_columnFunction_le_exp_degree {m : ℕ} (l : ℕ) (a : Fin m → ℕ)
    (g : Fin m →₀ ℕ) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖PeriodAnalytic.columnFunction l a g z‖ ≤
      Real.exp (R * l + ((∑ i, a i : ℕ) : ℝ) * Real.log (2 * R)) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h2R : 0 < 2 * R := by positivity
  let b : ℂ := ((∏ i, (a i).choose (g i) : ℕ) : ℂ)
  let d : ℕ := ∑ i : Fin m, (a i - g i)
  let A : ℕ := ∑ i, a i
  have hd : d ≤ A := Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
  have hb : ‖b‖ ≤ (2 : ℝ) ^ A := PeriodAnalytic.norm_binomial_product_le a g
  change ‖exponentialMonomial b (l : ℂ) d z‖ ≤ _
  calc
    _ ≤ ‖b‖ * Real.exp (‖(l : ℂ)‖ * R) * R ^ d :=
      norm_exponentialMonomial_le b (l : ℂ) d hR0 hz
    _ ≤ (2 : ℝ) ^ A * Real.exp ((l : ℝ) * R) * R ^ A := by
      rw [show ‖(l : ℂ)‖ = (l : ℝ) from Complex.norm_natCast l]
      apply mul_le_mul _ (pow_le_pow_right₀ hR hd) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = _ := by
      change _ = Real.exp (R * l + (A : ℝ) * Real.log (2 * R))
      rw [Real.exp_add, Real.exp_nat_mul (Real.log (2 * R)), Real.exp_log h2R, mul_pow]
      ring

end PiClose
