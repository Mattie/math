import AssemblyCircle

/-! Logarithmic shifts with exact cancellation of the rounded parameters. -/
namespace PiClose.Run
open PiMixedExponents Real Filter Finset
open scoped Topology
noncomputable section
variable {a d D : ℝ} (r : Run a d D)

theorem shift_bounds (hm : 0 < r.m) (i : Fin r.m) :
    0 ≤ r.shift i ∧ r.shift i ≤ 1 := by
  have h := r.M_pos hm
  refine ⟨mul_nonneg h.le (sub_nonneg.mpr (r.W.log_le i)),?_⟩
  have le : 1 ≤ r.M := by unfold M; exact_mod_cast hm
  calc
    _ ≤ r.M * (r.M^4)⁻¹ := mul_le_mul_of_nonneg_left (r.W.log_error i) h.le
    _ ≤ 1 := by
      rw [← div_eq_mul_inv,div_le_one (by positivity)]
      simpa using pow_le_pow_right₀ le (show 1 ≤ 4 by decide)

theorem drift_eq (hm : 0 < r.m) : r.drift = r.basis - r.S := by
  have h := r.M_pos hm
  have hp := r.t_pos hm
  have he : r.M = r.m := rfl
  unfold drift basis mean shift S MixedWeights.S
  rw [← mul_sum,sum_sub_distrib, ← sum_div,← he]
  field_simp
  rw [← r.t_sq]
  ring

theorem B_eq (hm : 0 < r.m) :
    r.B = exp (-(a*mean r.x.s)/r.t + r.bShift/r.M) := by
  have h := r.M_pos hm
  have hp := r.t_pos hm
  unfold B logB bShift basis
  congr 1
  field_simp
  rw [← r.t_sq]
  ring

theorem A_eq (hm : 0 < r.m) :
    r.A = exp ((mean r.x.l - (1-a)*mean r.x.s)/r.t + r.aShift/r.M) := by
  have h := r.M_pos hm
  have hp := r.t_pos hm
  unfold A logA aShift bShift
  rw [r.drift_eq hm, basis]
  congr 1
  field_simp
  rw [← r.t_sq]
  ring

theorem N_eq (hm : 0 < r.m) :
    r.N = mean (fun i => exp ((r.x.l i-r.x.s i)/r.t + r.shift i/r.M)) := by
  have h := r.M_pos hm
  unfold N
  congr 1
  ext i
  unfold shift
  rw [mul_div_cancel_left₀ _ h.ne']
  ring_nf

theorem shift_eq :
    r.aShift + r.bShift - mean r.shift = log r.cRatio := by
  unfold aShift drift
  ring

theorem log_ratio_lim (ha : 0 < a) (ha' : a < 1/2) (hd : 0 < d) :
    Tendsto (fun r => log r.cRatio) (large a d D) (𝓝 (log (1-2*a))) :=
  (cRatio_lim ha hd).log (by linarith)

theorem shifts_bounded (ha : 0 < a) (ha' : a < 1/2) (hd : 0 < d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ r in large a d D,
      |r.aShift| ≤ L ∧ |r.bShift| ≤ L ∧ ∀ i, |r.shift i| ≤ L := by
  let L := |log (1-2*a)| + 5
  have hl : 5 ≤ L := le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨L, by linarith,?_⟩
  filter_upwards [m_pos,(log_ratio_lim ha ha' hd).abs.eventually_lt_const
    (show |log (1-2*a)| < L-3 by dsimp [L]; linarith),K_large ha hd] with r hm hc h
  have dB : 0 ≤ r.drift ∧ r.drift ≤ 1 := mean_bounds hm (r.shift_bounds hm)
  have db : 0 ≤ r.bShift ∧ r.bShift ≤ 2 := by
    have e : r.bShift = a*r.drift + (a*r.S - log r.K) := by
      rw [r.drift_eq hm,bShift]; ring
    have hl : a*r.S - log 2 ≤ log r.K := r.W.log_K_ge h
    have hu : log r.K ≤ a*r.S := r.W.log_K_le ha.le
    rw [e]
    constructor <;> nlinarith [Real.log_two_lt_d9]
  refine ⟨?_,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  · rw [aShift,abs_le]
    have hh := abs_lt.mp hc
    constructor <;> linarith
  · intro i
    obtain ⟨h1,h2⟩ := r.shift_bounds hm i
    rw [abs_of_nonneg h1]
    linarith

#print axioms shifts_bounded
end
end PiClose.Run
