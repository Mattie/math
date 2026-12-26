import OAI.NumberTheory.PiExponent.Approximation.Parameters

/-!
# Base parameters for every exponent above one (Lemma E)

OpenAI's `exists_rational_parameters` needs `2 < ν`, because its gap condition is measured
against `1 - θ`. In the same-base argument the arithmetic lower bound has main term close to
`-(1 - B)`, so the gap condition is measured against `1 - tau` with `tau` just below `B`, and it
can be met for every `ν > 1`.

Following `HANDOFF.md` section 3.4, for a small rational `δ > 0` take

  `θ = 1 - δ`, `C = 1 + δ / 2`, `B = 1 - δ / 2 - δ ^ 2`, `A = 1 - δ / 2 - 2 * δ ^ 2`.

Then `ν * (A - θ) - (1 - B) = (ν - 1) * δ / 2 - (2 * ν + 1) * δ ^ 2 > 0` for small `δ`.

This file is an addition to OpenAI's library made on a local branch.
-/

namespace OAI

namespace PiExponent

namespace SameBase

/-- Lemma E. For every `ν > 1` there are base parameters whose `tau` is `B - γ / 2` for some
`0 < γ ≤ B`. In particular `0 < tau < B`, and the gap conditions hold with room `γ / 2`. -/
theorem exists_sameBase_parameters (ν : ℝ) (hν : 1 < ν) :
    ∃ (P : Parameters ν) (γ : ℝ), 0 < γ ∧ γ ≤ (P.B : ℝ) ∧ P.tau = (P.B : ℝ) - γ / 2 := by
  have hνpos : 0 < ν := by linarith
  have hbound : (0 : ℝ) < min (1 / 4) ((ν - 1) / (2 * (2 * ν + 1))) :=
    lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  obtain ⟨δ, hδpos, hδlt⟩ := exists_rat_btwn hbound
  have hδ4 : (δ : ℝ) < 1 / 4 := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδν : (δ : ℝ) < (ν - 1) / (2 * (2 * ν + 1)) := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hδν' : (δ : ℝ) * (2 * (2 * ν + 1)) < ν - 1 := (lt_div_iff₀ (by linarith)).mp hδν
  have hδ2 : (0 : ℝ) < (δ : ℝ) ^ 2 := by positivity
  have hδ3 : (0 : ℝ) < (δ : ℝ) ^ 3 := by positivity
  let theta : ℚ := 1 - δ
  let C : ℚ := 1 + δ / 2
  let B : ℚ := 1 - δ / 2 - δ ^ 2
  let A : ℚ := 1 - δ / 2 - 2 * δ ^ 2
  have hθ : (theta : ℝ) = 1 - δ := by
    simp only [theta]
    push_cast
    ring
  have hC : (C : ℝ) = 1 + δ / 2 := by
    simp only [C]
    push_cast
    ring
  have hB : (B : ℝ) = 1 - δ / 2 - δ ^ 2 := by
    simp only [B]
    push_cast
    ring
  have hA : (A : ℝ) = 1 - δ / 2 - 2 * δ ^ 2 := by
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
  have hBpos : 0 < (B : ℝ) := lt_trans hApos hAB
  -- the gap at `eta = 0`, measured against `B`
  have hg0 : 0 < ν * ((A : ℝ) - theta) - (1 - B) := by
    rw [hA, hB, hθ]
    nlinarith [mul_pos hδpos (sub_pos.mpr hδν')]
  -- choose `eta` so that half of that gap survives
  have hden : 0 < 2 * ν * (A : ℝ) := by positivity
  let eta : ℝ := min (1 / 2) ((ν * ((A : ℝ) - theta) - (1 - B)) / (2 * ν * A))
  have hηpos : 0 < eta := lt_min (by norm_num) (div_pos hg0 hden)
  have hη1 : eta < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hηle : eta * (2 * ν * (A : ℝ)) ≤ ν * ((A : ℝ) - theta) - (1 - B) :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hGBpos : 0 < ν * ((A : ℝ) * (1 - eta) - theta) - (1 - B) := by nlinarith
  have hGBle : ν * ((A : ℝ) * (1 - eta) - theta) - (1 - B) ≤
      ν * ((A : ℝ) - theta) - (1 - B) := by
    nlinarith [mul_pos hνpos (mul_pos hApos hηpos)]
  let γ : ℝ := min (ν * ((A : ℝ) * (1 - eta) - theta) - (1 - B)) B
  have hγpos : 0 < γ := lt_min hGBpos hBpos
  have hγGB : γ ≤ ν * ((A : ℝ) * (1 - eta) - theta) - (1 - B) := min_le_left _ _
  have hγB : γ ≤ (B : ℝ) := min_le_right _ _
  refine ⟨⟨theta, A, B, C, eta, (B : ℝ) - γ / 2, hθpos, hθA, hAB, hB1, ?_, hC1, hBC, hBCθ,
    hCθ1, hηpos, hη1, ?_⟩, γ, hγpos, hγB, rfl⟩
  · linarith
  · linarith

end SameBase

end PiExponent

end OAI
