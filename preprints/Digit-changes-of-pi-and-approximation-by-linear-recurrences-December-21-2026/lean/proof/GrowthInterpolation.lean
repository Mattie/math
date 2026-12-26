import AssemblyScales
import WeightsRational
import MeanInterpolation

open Filter
open scoped Topology

namespace PiClose

noncomputable section

namespace Run

variable {a d D : ℝ}

def growthDirection (r : Run a d D) : Fin r.m → ℂ := MixedWeights.direction r.x

def growthV (r : Run a d D) : Fin r.m → ℚ := fun i => r.W.u i * r.W.xCast i

def growthFullV (r : Run a d D) : Fin (r.m + 1) → ℚ := Fin.cases (r.W.κ : ℚ) r.growthV

def growthFullW (r : Run a d D) (w : ℚ) : Fin (r.m + 1) → ℚ := Fin.cases w r.W.xCast

structure GrowthInterpolation (r : Run a d D) : Prop where
  m_pos : 0 < r.m
  K_pos : 0 < r.W.K
  κ_pos : 0 < r.W.κ
  endpoint : (r.W.κ : ℚ) ≤ r.W.w₀
  ordinary : MeanInterpolation (meanOrdinaryJet (K := r.W.K) r.growthDirection)
    r.growthV r.W.xCast r.W.cOrd
  full : ∀ w : ℚ, (r.W.κ : ℚ) ≤ w → w ≤ r.W.w₀ →
    MeanInterpolation (meanFullJet (K := r.W.K) r.growthDirection)
      r.growthFullV (r.growthFullW w) (r.W.cFull w)

private theorem interpolation_mono {n K : ℕ} {v w : Fin n → ℚ}
    {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    {c d : ℝ} (h : MeanInterpolation J v w c) (hcd : c ≤ d) :
    MeanInterpolation J v w d := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun H hH q => ?_⟩
  obtain ⟨p, hp, hq⟩ := hB H hH q
  exact ⟨p, fun i hi => (hp i hi).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right hcd (show 0 ≤ (H : ℝ) by exact_mod_cast hH)) _), hq⟩

theorem eventually_growthInterpolation
    (ha : 0 < a) (ha' : a < 1/2) (hd : 0 < d) (hD : d < D)
    (ho : OrdinaryProductInterpolation) (hf : FullProductInterpolation) :
    ∀ᶠ r in large a d D, r.GrowthInterpolation := by
  have hproj : Tendsto (fun r : Run a d D => r.m) (large a d D) atTop := tendsto_comap
  filter_upwards [m_pos (a := a) (d := d) (D := D),
    hproj.eventually (MixedWeights.eventually_real_tests ha ha' hd hD)] with r hm hr
  obtain ⟨hK, hκ, hw, hO, hF⟩ := hr r.x r.W
  refine ⟨hm, hK, hκ, hw, ?_, ?_⟩
  · obtain ⟨s, _, hs, hI⟩ := hO.interpolation_below (Real.exp_pos _) ho hm hK
    exact interpolation_mono (MeanInterpolation.of_weighted hI) hs.le
  · intro w hlo hhi
    obtain ⟨hG, hV⟩ := hF w hlo hhi
    obtain ⟨s, _, hs, hI⟩ := hV.interpolation_below hG (Real.exp_pos _) hf hm hK
    exact interpolation_mono (MeanInterpolation.of_weighted hI) hs.le

theorem GrowthInterpolation.fullV_pos {r : Run a d D} (h : r.GrowthInterpolation) :
    ∀ i, 0 < r.growthFullV i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change 0 < (r.W.κ : ℚ)
    exact_mod_cast h.κ_pos
  · exact mul_pos (r.W.u_pos j) (r.W.xCast_pos j)

theorem GrowthInterpolation.fullW_pos {r : Run a d D} (h : r.GrowthInterpolation)
    {w : ℚ} (hw : (r.W.κ : ℚ) ≤ w) :
    ∀ i, 0 < r.growthFullW w i := by
  intro i
  refine Fin.cases ?_ (fun j => r.W.xCast_pos j) i
  exact (show 0 < (r.W.κ : ℚ) by exact_mod_cast h.κ_pos).trans_le hw

def GrowthBasis (r : Run a d D) (H : ℚ) :=
  MeanCutoffBasis (meanFullJet (K := r.W.K) r.growthDirection)
    r.growthFullV (r.growthFullW r.W.w₀) H

theorem GrowthInterpolation.exists_basis {r : Run a d D} (h : r.GrowthInterpolation) :
    Nonempty (∀ H : ℚ, r.GrowthBasis H) :=
  (h.full _ h.endpoint le_rfl).exists_basis h.fullV_pos (h.fullW_pos h.endpoint)

end Run

end

end PiClose

#print axioms PiClose.Run.eventually_growthInterpolation
