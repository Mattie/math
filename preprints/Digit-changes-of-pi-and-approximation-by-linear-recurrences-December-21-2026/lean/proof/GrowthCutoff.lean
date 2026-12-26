import GrowthBounds
import JoinedTransport
import AssemblyExact

open Filter
open scoped Topology

namespace PiClose.Run

noncomputable section

variable {a d D : ℝ}

/-- Apply the degree and power bounds to the same cutoff basis and sequence
provided by Proposition 17. -/
theorem growth_minors_of_mean_sequence {r : Run a d D} {η E : ℝ}
    (hI : r.GrowthInterpolation)
    (hdegree : r.growthDegree E < r.G η)
    (hpower : r.W.cFull r.W.w₀ / (r.M+2) < r.P)
    (hmax : r.W.cFull r.W.w₀ < 3/2)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (H : ι → ℚ) (b : ∀ T : ℚ, r.GrowthBasis T)
    (hH : Tendsto (fun j => (H j : ℝ)) l atTop)
    (hG : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in l, meanDegree (b (H j)) ≤ r.growthDegree E + δ) :
    r.Minors η := by
  classical
  have hκ : 0 < (r.W.κ : ℚ) := by exact_mod_cast hI.κ_pos
  have hv (i : Fin r.m) : 0 < r.growthV i := mul_pos (r.W.u_pos i) (r.W.xCast_pos i)
  have hi := hI.full r.W.w₀ hI.endpoint le_rfl
  have hP : ∀ᶠ j in l, meanPower (b (H j)) 0 ≤ r.P := by
    have h := hi.power_bound b (hI.fullW_pos hI.endpoint) hI.fullV_pos
      (Real.exp_pos _) hI.K_pos hH 0 (sub_pos.2 hpower)
    filter_upwards [h] with j hj
    rw [Nat.cast_add, Nat.cast_one] at hj
    unfold M at hj
    convert hj using 1
    ring_nf
  obtain ⟨B, hB⟩ := hi.max_degree
  have hcap : ∀ᶠ j in l, ∀ u ∈ (b (H j)).columns,
      (jetWeight (r.growthFullW r.W.w₀) u.exponent : ℝ) ≤ 2 * (H j : ℝ) := by
    filter_upwards [hH.eventually (eventually_ge_atTop (max 0 (2*B)))] with j hj u hu
    have hh : 0 ≤ (H j : ℝ) := (le_max_left _ _).trans hj
    have hB' := (le_max_right 0 (2*B)).trans hj
    have hd := hB (H j) (by exact_mod_cast hh) (b (H j)) u hu
    linarith [mul_le_mul_of_nonneg_right hmax.le hh]
  have hdet : ∀ᶠ j in l,
      letI := meanJetRowsFintype (K := r.W.K) r.growthFullV hI.fullV_pos (H j)
      (b (H j)).matrix.det ≠ 0 :=
    Eventually.of_forall fun j => by
      let := meanJetRowsFintype (K := r.W.K) r.growthFullV hI.fullV_pos (H j)
      exact (b (H j)).det_ne_zero
  have hdeg : ∀ᶠ j in l, meanDegree (b (H j)) ≤ r.G η := by
    filter_upwards [hG _ (sub_pos.2 hdegree)] with j hj
    linarith
  have hjoin := joined_cofinal_of_mean_sequence (J := 2) (G₀ := r.G η) (P₀ := r.P)
    hκ hv H (fun j => b (H j)) hH hdet hcap
      (fun δ hδ => hdeg.mono fun j hj => hj.trans (by linarith))
      (fun δ hδ => hP.mono fun j hj => hj.trans (by linarith))
  have hV : (fun i => (r.growthV i : ℝ)) = r.v := by
    funext i
    change ((r.W.u i * r.W.xCast i : ℚ) : ℝ) = (r.W.u i : ℝ) * (r.W.xCast i : ℝ)
    exact Rat.cast_mul _ _
  have hX : (fun i => (r.W.xCast i : ℝ)) = upperRoundedWeights r.x.q := r.X_eq.symm
  have hdir : r.growthDirection = r.direction := rfl
  rw [hV, hX, hdir] at hjoin
  unfold Minors
  push_cast at hjoin
  exact hjoin

theorem eventually_growthEntropyData (ha : 0 < a) (ha' : a < 1/2) (hd : 0 < d) (hD : d < D) :
    ∀ᶠ r in large a d D,
      let ε := (D+1)/r.t
      0 < ε ∧ ε ≤ 1 ∧ 0 ≤ r.growthAo ∧ r.growthAo ≤ ε ∧
      ∀ i, |r.growthBi i| ≤ ε := by
  have h := (t_top (a:=a) (d:=d) (D:=D)).const_div_atTop (D+1)
  filter_upwards [m_pos (a:=a) (d:=d) (D:=D),
    h.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_growthBounds ha ha' hd hD (η := 1) (by norm_num)] with r hm hb hr
  have htp := r.t_pos hm
  have hDp := hd.trans hD
  exact ⟨by positivity, hb.le, hr.2.2.2.1, hr.2.2.1, fun i => (hr.1 i).2⟩

end

end PiClose.Run

#print axioms PiClose.Run.growth_minors_of_mean_sequence
