import OAI.NumberTheory.PiExponent.Approximation.Parameters

/-!
# Base parameters for partly smooth denominators

In the partly smooth argument the denominators are `q = c * g ^ n` with `c ≤ q ^ δ`, so the
base `g` carries at least the share `1 - δ` of `log q`. The arithmetic lower bound then has
main term close to `-(1 - ((1 - δ) * B + δ * θ))`, and the gap condition of `Parameters ν` can
be met for every `ν > 1 + δ`.

The rational parameters are those of Lemma E (`SameBaseParameters.lean`): for a small rational
`t > 0`,

  `θ = 1 - t`, `C = 1 + t / 2`, `B = 1 - t / 2 - t ^ 2`, `A = 1 - t / 2 - 2 * t ^ 2`.

Then

  `ν * (A - θ) - (1 - (1 - δ) * B - δ * θ) = t * ((ν - 1 - δ) / 2 - (2 * ν + 1 - δ) * t)`,

which is positive for small `t`. Only `eta` and `tau` are chosen differently from Lemma E.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

/-- Base parameters for the share `1 - δ`. For `δ ≥ 0` and `ν > 1 + δ` there are base
parameters whose `tau` is `(1 - δ) * B + δ * θ - γ / 2` for some `0 < γ ≤ 1 / 2`. The gap
conditions of `Parameters ν` then hold with room `γ / 2`. The main theorem uses this for
`δ ≤ 1` only. -/
theorem exists_partlySmooth_parameters (ν δ : ℝ) (hδ0 : 0 ≤ δ) (hν : 1 + δ < ν) :
    ∃ (P : Parameters ν) (γ : ℝ), 0 < γ ∧ γ ≤ 1 / 2 ∧
      P.tau = (1 - δ) * (P.B : ℝ) + δ * (P.theta : ℝ) - γ / 2 := by
  have hνpos : 0 < ν := by linarith
  have hden0 : 0 < 2 * (2 * ν + 1 - δ) := by linarith
  have hbound : (0 : ℝ) < min (1 / 4) ((ν - 1 - δ) / (2 * (2 * ν + 1 - δ))) :=
    lt_min (by norm_num) (div_pos (by linarith) hden0)
  obtain ⟨t, htpos, htlt⟩ := exists_rat_btwn hbound
  have ht4 : (t : ℝ) < 1 / 4 := lt_of_lt_of_le htlt (min_le_left _ _)
  have htν : (t : ℝ) < (ν - 1 - δ) / (2 * (2 * ν + 1 - δ)) :=
    lt_of_lt_of_le htlt (min_le_right _ _)
  have htν' : (t : ℝ) * (2 * (2 * ν + 1 - δ)) < ν - 1 - δ := (lt_div_iff₀ hden0).mp htν
  have ht2 : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
  have ht3 : (0 : ℝ) < (t : ℝ) ^ 3 := by positivity
  let theta : ℚ := 1 - t
  let C : ℚ := 1 + t / 2
  let B : ℚ := 1 - t / 2 - t ^ 2
  let A : ℚ := 1 - t / 2 - 2 * t ^ 2
  have hθ : (theta : ℝ) = 1 - t := by
    simp only [theta]
    push_cast
    ring
  have hC : (C : ℝ) = 1 + t / 2 := by
    simp only [C]
    push_cast
    ring
  have hB : (B : ℝ) = 1 - t / 2 - t ^ 2 := by
    simp only [B]
    push_cast
    ring
  have hA : (A : ℝ) = 1 - t / 2 - 2 * t ^ 2 := by
    simp only [A]
    push_cast
    ring
  have hθpos : 0 < (theta : ℝ) := by rw [hθ]; linarith
  have hθA : (theta : ℝ) < A := by rw [hθ, hA]; nlinarith
  have hAB : (A : ℝ) < B := by rw [hA, hB]; linarith
  have hB1 : (B : ℝ) < 1 := by rw [hB]; linarith
  have hC1 : 1 < (C : ℝ) := by rw [hC]; linarith
  have hBC : (B : ℝ) < 1 / C := by
    rw [lt_div_iff₀ (by linarith), hB, hC]
    nlinarith
  have hBCθ : (B : ℝ) < (C : ℝ) * theta := by rw [hB, hC, hθ]; nlinarith
  have hCθ1 : (C : ℝ) * theta < 1 := by rw [hC, hθ]; nlinarith
  have hApos : 0 < (A : ℝ) := lt_trans hθpos hθA
  -- the gap at `eta = 0`, measured against `(1 - δ) * B + δ * θ`
  have hg0 : 0 < ν * ((A : ℝ) - theta) - (1 - ((1 - δ) * B + δ * theta)) := by
    have hprod := mul_pos htpos (sub_pos.mpr htν')
    have hexp : ν * ((A : ℝ) - theta) - (1 - ((1 - δ) * B + δ * theta)) =
        (t : ℝ) * (ν - 1 - δ - (t : ℝ) * (2 * (2 * ν + 1 - δ))) / 2 := by
      rw [hA, hB, hθ]
      ring
    rw [hexp]
    positivity
  -- choose `eta` so that half of that gap survives
  have hden : 0 < 2 * ν * (A : ℝ) := by positivity
  let eta : ℝ := min (1 / 2)
    ((ν * ((A : ℝ) - theta) - (1 - ((1 - δ) * B + δ * theta))) / (2 * ν * A))
  have hηpos : 0 < eta := lt_min (by norm_num) (div_pos hg0 hden)
  have hη1 : eta < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hηle : eta * (2 * ν * (A : ℝ)) ≤
      ν * ((A : ℝ) - theta) - (1 - ((1 - δ) * B + δ * theta)) :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hsplit : ν * ((A : ℝ) * (1 - eta) - theta) - (1 - ((1 - δ) * B + δ * theta)) =
      ν * ((A : ℝ) - theta) - (1 - ((1 - δ) * B + δ * theta)) - eta * (2 * ν * (A : ℝ)) / 2 := by
    ring
  have hGpos : 0 < ν * ((A : ℝ) * (1 - eta) - theta) - (1 - ((1 - δ) * B + δ * theta)) := by
    rw [hsplit]
    linarith
  have hGle : ν * ((A : ℝ) * (1 - eta) - theta) - (1 - ((1 - δ) * B + δ * theta)) ≤
      ν * ((A : ℝ) - theta) - (1 - ((1 - δ) * B + δ * theta)) := by
    rw [hsplit]
    have : 0 < eta * (2 * ν * (A : ℝ)) := mul_pos hηpos hden
    linarith
  let γ : ℝ :=
    min (ν * ((A : ℝ) * (1 - eta) - theta) - (1 - ((1 - δ) * B + δ * theta))) (1 / 2)
  have hγpos : 0 < γ := lt_min hGpos (by norm_num)
  have hγG : γ ≤ ν * ((A : ℝ) * (1 - eta) - theta) - (1 - ((1 - δ) * B + δ * theta)) :=
    min_le_left _ _
  have hγhalf : γ ≤ 1 / 2 := min_le_right _ _
  refine ⟨⟨theta, A, B, C, eta, (1 - δ) * (B : ℝ) + δ * (theta : ℝ) - γ / 2, hθpos, hθA, hAB,
    hB1, ?_, hC1, hBC, hBCθ, hCθ1, hηpos, hη1, ?_⟩, γ, hγpos, hγhalf, rfl⟩
  · linarith
  · linarith

end SameBase

end PiExponent

end OAI
