import OAI.NumberTheory.PiExponent.Approximation.MatrixCounting
import OAI.NumberTheory.PiExponent.SameBase.ArithmeticBound

/-!
# The counting limit for Lemma C

`lowLabelCount / (number of rows)` tends to `(m + 1) * v0 * A ^ m / (w0 * θ ^ m)` as the degree
`H` tends to infinity. This is the limit `η'_H → η'` of Lemma C in `HANDOFF.md` (Step 8). It
follows from OpenAI's two simplex counts in `MatrixCounting.lean`.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

open scoped BigOperators
open Filter Topology

theorem tendsto_lowLabel_ratio {m : ℕ} (K : ℕ) (w0 v0 θ A : ℚ) (q : Fin m → ℕ)
    (hK : 0 < K) (hw0 : 0 < w0) (hv0 : 0 < v0) (hθ : 0 < θ) (hA : 0 < A)
    (hq : ∀ i, 2 ≤ q i) :
    Tendsto (fun H : ℝ => (lowLabelCount K (w0 : ℝ) q (A : ℝ) H : ℝ) /
        MatrixCounting.rowCount K v0 θ q H) atTop
      (𝓝 (((m : ℝ) + 1) * (v0 : ℝ) * (A : ℝ) ^ m / ((w0 : ℝ) * (θ : ℝ) ^ m))) := by
  have hw0R : (0 : ℝ) < w0 := by exact_mod_cast hw0
  have hvR : (0 : ℝ) < v0 := by exact_mod_cast hv0
  have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hfloor : Tendsto (fun H : ℝ => ((⌊H / (w0 : ℝ)⌋₊ : ℝ) + 1) / H) atTop
      (𝓝 (1 / (w0 : ℝ))) := by
    have h1 := tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / (w0 : ℝ)) (by positivity)
    have h2 : Tendsto (fun H : ℝ => 1 / H) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h3 := h1.add h2
    rw [add_zero] at h3
    apply h3.congr'
    filter_upwards with H
    rw [one_div_mul_eq_div, add_div]
  have hρ := MatrixCounting.tendsto_row_lowIndex_ratio K v0 θ A q hv0 hθ hA hq
  have hρne : (K : ℝ) * (θ : ℝ) ^ m / (((m : ℝ) + 1) * (v0 : ℝ) * (A : ℝ) ^ m) ≠ 0 := by
    positivity
  have hprod := ((hfloor.mul (hρ.inv₀ hρne)).const_mul (K : ℝ))
  have hlim : (K : ℝ) * (1 / (w0 : ℝ) *
      ((K : ℝ) * (θ : ℝ) ^ m / (((m : ℝ) + 1) * (v0 : ℝ) * (A : ℝ) ^ m))⁻¹) =
      ((m : ℝ) + 1) * (v0 : ℝ) * (A : ℝ) ^ m / ((w0 : ℝ) * (θ : ℝ) ^ m) := by
    field_simp
  rw [hlim] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  simp only [lowLabelCount, MatrixCounting.lowIndexCount, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, inv_div]
  by_cases hrow : MatrixCounting.rowCount K v0 θ q H = 0
  · simp [hrow]
  · field_simp

end SameBase

end PiExponent

end OAI
