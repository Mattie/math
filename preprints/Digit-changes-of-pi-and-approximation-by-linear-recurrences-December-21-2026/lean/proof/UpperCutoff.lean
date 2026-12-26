import UpperRows

open scoped BigOperators Topology
open Filter OAI.PiExponent OAI.PiExponent.MatrixTranslation

namespace PiClose

noncomputable def upperQuadraticConstant {m : ℕ} (K : ℕ) (κ : ℝ)
    (v w : Fin m → ℝ) (A c : ℝ) : ℝ :=
  A ^ (m + 2) * κ * (∏ i, v i) / (2 * c * (m + 2) * (K : ℝ) * (∏ i, w i))

noncomputable def upperCutoffCost {m : ℕ} (K : ℕ) (κ : ℝ)
    (v x w : Fin m → ℝ) (J A c H : ℝ) : ℝ :=
  ((realWeightedSimplex (Fin.cons 1 (Fin.cons 1 w)) (A * H)).card : ℝ) /
      (2 * c * ((upperRowCount K κ v H : ℝ) * H)) +
    (K : ℝ) * ((strictWeightedSimplex (Fin.cons κ (Fin.cons κ v)) H).card : ℝ) *
      Real.log 2 / ((upperRowCount K κ v H : ℝ) * H) +
    (Real.log (upperRowCount K κ v H : ℝ) + c + Real.log 2 +
      Real.log ((transverseIndices x (J * H)).card : ℝ)) / H

theorem tendsto_upperCutoffCost {m K : ℕ} {κ J A c : ℝ} {v x w : Fin m → ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hv : ∀ i, 0 < v i)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i)
    (hJ : 0 < J) (hA : 0 < A) (hc : 0 < c) :
    Tendsto (upperCutoffCost K κ v x w J A c) atTop
      (𝓝 (upperQuadraticConstant K κ v w A c + Real.log 2 / (κ * (m + 2)))) := by
  let M := upperRowCount K κ v
  let S := fun H => (realWeightedSimplex (Fin.cons 1 (Fin.cons 1 w)) (A * H)).card
  let U := fun H => (strictWeightedSimplex (Fin.cons κ (Fin.cons κ v)) H).card
  let p := simplexDensity (Fin.cons κ v)
  let q := simplexDensity (Fin.cons 1 (Fin.cons 1 w))
  let t := simplexDensity (Fin.cons κ (Fin.cons κ v))
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hp : 0 < p := simplexDensity_pos _ (upper_finCons_pos hκ hv)
  have hM : Tendsto (fun H : ℝ => (M H : ℝ) * H / H ^ (m + 2)) atTop
      (𝓝 ((K : ℝ) * p)) := by
    apply (tendsto_upperRowCount (K := K) hκ hv).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    change (M H : ℝ) / H ^ (m + 1) = _
    rw [show m + 2 = (m + 1) + 1 by omega, pow_succ _ (m + 1)]
    field_simp
  have hS : Tendsto (fun H : ℝ => (S H : ℝ) / H ^ (m + 2)) atTop
      (𝓝 (q * A ^ (m + 2))) := by
    have ht := ((tendsto_simplex _ (upper_finCons_pos zero_lt_one
      (upper_finCons_pos zero_lt_one hw))).comp
      (Tendsto.const_mul_atTop hA (tendsto_id (α := ℝ)))).mul_const (A ^ (m + 2))
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    change (S H : ℝ) / (A * H) ^ (m + 2) * A ^ (m + 2) = _
    rw [mul_pow]
    field_simp
  have hU : Tendsto (fun H : ℝ => (U H : ℝ) / H ^ (m + 2)) atTop (𝓝 t) :=
    tendsto_strictSimplex _ (upper_finCons_pos hκ (upper_finCons_pos hκ hv))
  have h1 : Tendsto (fun H : ℝ => (S H : ℝ) / (2 * c * ((M H : ℝ) * H))) atTop
      (𝓝 (upperQuadraticConstant K κ v w A c)) := by
    have hb := hS.div (hM.const_mul (2 * c)) (by positivity)
    have he : q * A ^ (m + 2) / (2 * c * ((K : ℝ) * p)) =
        upperQuadraticConstant K κ v w A c := by
      have hvp : 0 < ∏ i, v i := Finset.prod_pos (fun i _ => hv i)
      have hwp : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hw i)
      dsimp only [p, q, simplexDensity, upperQuadraticConstant]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
      rw [show (m + 2).factorial = (m + 2) * (m + 1).factorial by rw [Nat.factorial_succ]]
      push_cast
      field_simp
    rw [he] at hb
    apply hb.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    change (S H : ℝ) / H ^ (m + 2) /
      (2 * c * ((M H : ℝ) * H / H ^ (m + 2))) = _
    have hm : (0 : ℝ) < M H := by
      unfold M
      exact_mod_cast upperRows_pos hK hκ hv hH
    field_simp
  have h2 : Tendsto (fun H : ℝ => (K : ℝ) * (U H : ℝ) * Real.log 2 /
      ((M H : ℝ) * H)) atTop (𝓝 (Real.log 2 / (κ * (m + 2)))) := by
    have hb := ((hU.const_mul (K : ℝ)).mul_const (Real.log 2)).div hM (mul_pos hk hp).ne'
    have he : (K : ℝ) * t * Real.log 2 / ((K : ℝ) * p) =
        Real.log 2 / (κ * (m + 2)) := by
      have hvp : 0 < ∏ i, v i := Finset.prod_pos (fun i _ => hv i)
      dsimp only [p, t, simplexDensity]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [show (m + 2).factorial = (m + 2) * (m + 1).factorial by rw [Nat.factorial_succ]]
      push_cast
      field_simp
    rw [he] at hb
    apply hb.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    change ((K : ℝ) * ((U H : ℝ) / H ^ (m + 2)) * Real.log 2) /
      ((M H : ℝ) * H / H ^ (m + 2)) = _
    have hm : (0 : ℝ) < M H := by
      unfold M
      exact_mod_cast upperRows_pos hK hκ hv hH
    field_simp
  have hr : Tendsto (fun H : ℝ => (Real.log (M H : ℝ) + c + Real.log 2 +
      Real.log ((transverseIndices x (J * H)).card : ℝ)) / H) atTop (𝓝 0) := by
    have hconst : Tendsto (fun H : ℝ => (c + Real.log 2) / H) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (c + Real.log 2)
    convert ((tendsto_logUpperRowCount_div hK hκ hv).add hconst).add
      (tendsto_logTransverse_div x J hx hJ) using 1
    · funext H
      dsimp [M]
      ring
    · simp
  have ht := (h1.add h2).add hr
  rw [add_zero] at ht
  exact ht

end PiClose


