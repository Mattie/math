import AssemblyPost
import JoinedComparison

/-! Exact volume, moment and deficit identities at the chosen parameters. -/
namespace PiClose.Run
open Real Filter Finset PiMixedExponents OAI.PiExponent
noncomputable section
variable {a d D : ℝ} (r : Run a d D)

def ν (i : Fin r.m) := exp (r.x.l i/r.t)
def direction (i : Fin r.m) := approximatePeriod (r.x.p i) (r.x.q i)
def Minors (η : ℝ) : Prop := JoinedCofinalMinors r.W.K r.k r.w r.v
  (upperRoundedWeights r.x.q) r.direction 2 (r.G η) r.P

theorem X_eq : upperRoundedWeights r.x.q = r.X := by
  ext i; simp [upperRoundedWeights,X,MixedWeights.xCast]
theorem X_pos (i : Fin r.m) : 0 < r.X i := by
  exact (sq_pos_of_pos (r.M_pos i.pos)).trans_le (r.X_le i)
theorem v_pos (i : Fin r.m) : 0 < r.v i :=
  (sq_pos_of_pos (r.M_pos i.pos)).trans_le (r.v_ge i)
theorem ν_le (i : Fin r.m) : r.ν i ≤ r.maxU :=
  exp_le_exp.mpr (div_le_div_of_nonneg_right (r.x.bounded i).2.1 r.t_nonneg)
theorem ratio (i : Fin r.m) : r.X i / r.v i = (r.W.u i:ℝ)⁻¹ := by
  have hx := r.X_pos i
  have hu : (0:ℝ) < r.W.u i := by exact_mod_cast r.W.u_pos i
  unfold v; field_simp

theorem volume (ha : 0 < a) (hs : 0 < r.S) :
    upperVolumeRatio r.W.K r.k r.w r.X r.v = 1 := by
  have hK := r.K_pos ha
  have hk := r.k_pos hs
  have hu : (0:ℝ) < r.W.U := by exact_mod_cast r.W.U_pos
  have hp : (∏ i, (r.W.u i:ℝ)) = (r.W.U:ℝ) := by simp [MixedWeights.U]
  have hw : r.w = r.k * r.W.U/r.K := by simp [w,MixedWeights.w₀,k,K]
  unfold upperVolumeRatio
  simp_rw [r.ratio, prod_inv_distrib,hp,hw]
  change r.K * _ * _ = _
  field_simp

theorem W_limit (hm : 0 < r.m) : joinedRowLimit r.v r.X = r.Wbar := by
  have h := r.M_pos hm
  have eq (i : Fin r.m) : exp (-log (r.W.u i:ℝ)) = (r.W.u i:ℝ)⁻¹ := by
    rw [exp_neg,exp_log (by exact_mod_cast r.W.u_pos i)]
  unfold Wbar mean joinedRowLimit
  simp_rw [eq,r.ratio]
  have h' : 0 < (r.m:ℝ) := h
  unfold M
  field_simp

theorem N_limit (hm : 0 < r.m) :
    joinedRowLimit r.v (fun i => r.ν i * r.X i) = r.Nbar := by
  have h' : 0 < (r.m:ℝ) := by positivity
  have eq (i : Fin r.m) : r.ν i * r.X i / r.v i =
      exp (r.x.l i / r.t - log (r.W.u i:ℝ)) := by
    rw [mul_div_assoc,r.ratio,exp_sub,exp_log (by exact_mod_cast r.W.u_pos i),div_eq_mul_inv]
    rfl
  unfold Nbar N joinedRowLimit mean
  simp_rw [eq]
  unfold M
  field_simp

theorem ν_prod : ∏ i, r.ν i = exp ((∑ i, r.x.l i)/r.t) := by
  unfold ν
  rw [← exp_sum, sum_div]

theorem B_power (ha : 0 < a) (hm : 0 < r.m) : r.K * r.B^r.m = 1 := by
  rw [B,← exp_nat_mul,logB]
  change r.K * exp (r.M * (-log r.K / r.M)) = 1
  rw [mul_div_cancel₀ _ (r.M_pos hm).ne',exp_neg,exp_log (r.K_pos ha),
    mul_inv_cancel₀ (r.K_pos ha).ne']

theorem A_power (ha : 0 < a) (hm : 0 < r.m) (hs : 0 < r.S) (hc : 0 < r.C) :
    r.w * r.A^r.m = r.C * ∏ i, r.ν i := by
  have hK := r.K_pos ha
  have hk := r.k_pos hs
  have hM := r.M_pos hm
  have hcr : 0 < r.cRatio := div_pos hc hk
  have hw : r.w = r.k * exp r.S / r.K := by
    unfold w MixedWeights.w₀ S k K
    push_cast
    rw [r.W.U_real]
  have h1 : (r.m:ℝ) * r.logA = (∑ i, r.x.l i)/r.t +
      (log r.K - r.S + log r.cRatio) := by
    unfold logA mean
    change r.M * ((_ / r.M) / r.t + _) = _
    rw [mul_add,mul_div_cancel₀ _ hM.ne',← mul_div_assoc r.M, mul_div_cancel₀ _ hM.ne']
  rw [A, ← exp_nat_mul,h1,exp_add,exp_add,exp_sub,exp_log hK,exp_log hcr,r.ν_prod,hw,cRatio]
  field_simp

#print axioms A_power
#print axioms volume
end
end PiClose.Run
