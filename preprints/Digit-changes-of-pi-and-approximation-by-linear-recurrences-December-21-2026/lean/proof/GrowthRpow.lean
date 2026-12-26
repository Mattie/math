import GrowthCutoff
import MeanRpow

open Filter Real
open scoped Topology

namespace PiClose.Run

noncomputable section

variable {a d D : ℝ} (r : Run a d D)

def growthSlopeFactor : ℝ :=
  exp ((3 * log (r.M+1) + log r.K - r.S - log r.k) / (r.M+1))

theorem growthSlopeFactor_pos : 0 < r.growthSlopeFactor := exp_pos _

theorem growth_cFull_eq_meanSlope {w : ℚ} (hk : 0 < r.k) (hw : 0 < w) :
    r.W.cFull w = meanSlope r.m r.growthSlopeFactor w := by
  have hwR : 0 < (w : ℝ) := by exact_mod_cast hw
  unfold meanSlope growthSlopeFactor MixedWeights.cFull MixedWeights.cFullLog
  rw [rpow_def_of_pos hwR, ← exp_add]
  change exp ((3 * log (r.M+1) + log r.K - r.S + log ((w : ℝ) / r.k)) / (r.M+1)) =
    exp ((3 * log (r.M+1) + log r.K - r.S - log r.k) / (r.M+1) +
      log (w : ℝ) * (1/(r.M+1)))
  rw [log_div hwR.ne' hk.ne']
  congr 1
  ring

theorem growthLambdaOrd_eq_rpow (ha : 0 ≤ a) :
    r.growthLambdaOrd = (r.K / (r.W.U : ℝ)) ^ (1 / r.M) := by
  have hK : 0 < r.K := by
    change 0 < (r.W.K : ℝ)
    exact_mod_cast r.W.K_pos ha
  have hU : 0 < (r.W.U : ℝ) := by exact_mod_cast r.W.U_pos
  rw [rpow_def_of_pos (div_pos hK hU), log_div hK.ne' hU.ne', r.W.U_real, log_exp]
  unfold growthLambdaOrd growthL S
  congr 1
  ring

theorem growthAf_eq_rpow : r.growthAf = (r.M+1) ^ (3/(r.M+1)) := by
  rw [rpow_def_of_pos (show 0 < r.M+1 by linarith [r.M_nonneg])]
  unfold growthAf growthAfLog
  congr 1
  ring

theorem growthBi_eq (i : Fin r.m) : r.growthBi i = r.growthL + log (r.W.u i : ℝ) := by
  have hu : 0 < (r.W.u i : ℝ) := by exact_mod_cast r.W.u_pos i
  rw [growthBi, growthLambdaOrd, log_mul (exp_ne_zero _) hu.ne', log_exp]

theorem GrowthInterpolation.full_meanSlope {r : Run a d D} (h : r.GrowthInterpolation)
    (w : ℚ) (hκ : (r.W.κ : ℚ) ≤ w) (hw₀ : w ≤ r.W.w₀) :
    MeanInterpolation (meanFullJet (K := r.W.K) r.growthDirection)
      r.growthFullV (r.growthFullW w) (meanSlope r.m r.growthSlopeFactor w) := by
  have hk : 0 < r.k := by
    change 0 < (r.W.κ : ℝ)
    exact_mod_cast h.κ_pos
  have hw : 0 < w := (show 0 < (r.W.κ : ℚ) by exact_mod_cast h.κ_pos).trans_le hκ
  rw [← r.growth_cFull_eq_meanSlope hk hw]
  exact h.full w hκ hw₀

theorem GrowthInterpolation.exists_basis_on {r : Run a d D}
    (h : r.GrowthInterpolation) :
    Nonempty (∀ w : ℚ, (r.W.κ : ℚ) ≤ w → w ≤ r.W.w₀ → ∀ H : ℚ,
      MeanCutoffBasis (meanFullJet (K := r.W.K) r.growthDirection)
        r.growthFullV (r.growthFullW w) H) := by
  classical
  exact ⟨fun w hκ hw₀ => Classical.choice
    ((h.full w hκ hw₀).exists_basis h.fullV_pos (h.fullW_pos hκ))⟩

end

end PiClose.Run

#print axioms PiClose.Run.GrowthInterpolation.full_meanSlope
