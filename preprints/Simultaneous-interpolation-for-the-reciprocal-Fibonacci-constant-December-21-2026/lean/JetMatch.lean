module

public import JetEval
public import JetOrbit
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

open Filter Polynomial
open scoped PowerSeries Topology

namespace Thin

theorem jetEval_formal_step (q y : ℝ) (a b c d : ℝ[X]) (w : ℝ⟦X⟧)
    (hw : (c : ℝ⟦X⟧) + (d : ℝ⟦X⟧)*w -
      ((a : ℝ⟦X⟧) + (b : ℝ⟦X⟧)*w) * PowerSeries.rescale q w = 0)
    (hy : JetSummable w y) (hqy : JetSummable w (q*y)) :
    c.eval y + d.eval y*jetEval w y =
      (a.eval y+b.eval y*jetEval w y)*jetEval w (q*y) := by
  have ha := jet_summable_polynomial a y
  have hb := jet_summable_polynomial b y
  have hc := jet_summable_polynomial c y
  have hd := jet_summable_polynomial d y
  have hleft := jet_summable_add hc (jet_summable_mul hd hy)
  have hsmall := jet_summable_add ha (jet_summable_mul hb hy)
  have hscaled := jet_summable_rescale q hqy
  have hright := jet_summable_mul hsmall hscaled
  have h := congrArg (fun p => jetEval p y) hw
  rw [jetEval_sub hleft hright, jetEval_add hc (jet_summable_mul hd hy),
    jetEval_mul hsmall hscaled, jetEval_add ha (jet_summable_mul hb hy),
    jetEval_mul hd hy, jetEval_mul hb hy, jetEval_rescale,
    jetEval_polynomial, jetEval_polynomial, jetEval_polynomial, jetEval_polynomial,
    jetEval_zero, sub_eq_zero] at h
  exact h

set_option maxHeartbeats 700000 in
/-- The evaluated formal slope is the observed error slope on a tail
when the latter obeys the transfer identity and remains bounded. -/
theorem jetEval_matches_tail
    (q : ℝ) (a b c d : ℝ[X]) (w : ℝ⟦X⟧) (sample slope : ℕ → ℝ)
    (hy : Tendsto sample atTop (𝓝 0)) (hscale : ∀ n, sample (n+1) = q*sample n)
    (hb0 : b.eval 0 = 0) (hd0 : d.eval 0 ≠ 0)
    (hdet0 : a.eval 0*d.eval 0-b.eval 0*c.eval 0 = 0)
    (hw : (c : ℝ⟦X⟧) + (d : ℝ⟦X⟧)*w -
      ((a : ℝ⟦X⟧) + (b : ℝ⟦X⟧)*w) * PowerSeries.rescale q w = 0)
    (hw0 : PowerSeries.constantCoeff w = 0)
    (hGeo : ∃ R > 0, ∀ n, |PowerSeries.coeff n w| ≤ R^n)
    (hRaw : ∀ᶠ n in atTop, |slope n| ≤ 1 ∧
      c.eval (sample n)+d.eval (sample n)*slope n =
        (a.eval (sample n)+b.eval (sample n)*slope n)*slope (n+1)) :
    ∀ᶠ n in atTop, jetEval w (sample n) = slope n := by
  obtain ⟨R, hR, hRbound⟩ := hGeo
  let δ := |d.eval 0|/4
  have hδ : 0 < δ := div_pos (abs_pos.mpr hd0) (by norm_num)
  have h (b' : ℝ[X]) : Tendsto (fun n => |b'.eval (sample n)|) atTop (𝓝 |b'.eval 0|) := by
    have hpoly : Continuous b'.eval := by
      simp only [Polynomial.eval_eq_sum_range]
      exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_id.pow i))
    exact (continuous_abs.comp hpoly).continuousAt.tendsto.comp hy
  have hb := h b
  rw [hb0, abs_zero] at hb
  have hBe : ∀ᶠ n in atTop, |b.eval (sample n)| ≤ δ :=
    (hb.eventually (Iio_mem_nhds hδ)).mono (fun _ h => le_of_lt h)
  have hδd : 2*δ < |d.eval 0| := by
    dsimp [δ]
    linarith only [abs_pos.mpr hd0]
  have hDe : ∀ᶠ n in atTop, 2*δ ≤ |d.eval (sample n)| :=
    ((h d).eventually (Ioi_mem_nhds hδd)).mono (fun _ h => le_of_lt h)
  have hT := h (a*d-b*c)
  simp only [eval_sub, eval_mul, hdet0, abs_zero] at hT
  have hTe : ∀ᶠ n in atTop, |a.eval (sample n)*d.eval (sample n) -
      b.eval (sample n)*c.eval (sample n)| ≤ δ^2/2 :=
    (hT.eventually (Iio_mem_nhds (by positivity : 0 < δ^2/2))).mono (fun _ h => le_of_lt h)
  have hRs : Tendsto (fun n => R*|sample n|) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, abs_zero, mul_zero] using
      ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.comp hy).const_mul R
  have hRe : ∀ᶠ n in atTop, R*|sample n| < 1/2 :=
    hRs.eventually (Iio_mem_nhds (by norm_num))
  have hAll := hBe.and (hDe.and (hTe.and (hRe.and hRaw)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hAll
  let F (p : ℝ[X]) (n : ℕ) := p.eval (sample (N+n))
  let u (n : ℕ) := jetEval w (sample (N+n))
  let v (n : ℕ) := slope (N+n)
  have hcoeff (i : ℕ) : ‖PowerSeries.coeff i w‖ ≤ (1 : ℝ)*R^i := by
    simpa only [Real.norm_eq_abs, one_mul] using hRbound i
  have hsmall (n : ℕ) : R*‖sample (N+n)‖ < 1/2 := by
    simpa only [Real.norm_eq_abs] using (hN (N+n) (Nat.le_add_right ..)).2.2.2.1
  have hsumm (n : ℕ) : JetSummable w (sample (N+n)) :=
    jet_summable_of_geometric hR.le hcoeff ((hsmall n).trans (by norm_num))
  have hzero (i : ℕ) (hi : i < 1) : PowerSeries.coeff i w = 0 := by
    have hi' : i=0 := by omega
    simpa only [hi', PowerSeries.coeff_zero_eq_constantCoeff_apply] using hw0
  have hu (n : ℕ) : |u n| ≤ 1 := by
    have hd := jetEval_tail (M := (1 : ℝ)) (J := 1) zero_le_one hR.le hcoeff hzero
      ((hsmall n).trans (by norm_num))
    have hh : 0 < 1-R*‖sample (N+n)‖ := by linarith [hsmall n]
    calc
      _ ≤ R*‖sample (N+n)‖ / (1-R*‖sample (N+n)‖) := by
        simpa only [u, Real.norm_eq_abs, one_mul, pow_one] using hd
      _ ≤ 1 := (div_le_iff₀ hh).mpr (by linarith [hsmall n])
  have hFu (n : ℕ) : F c n+F d n*u n = (F a n+F b n*u n)*u (n+1) := by
    have he : sample (N+(n+1)) = q*sample (N+n) := by rw [← Nat.add_assoc, hscale]
    have hm : JetSummable w (q*sample (N+n)) := he ▸ hsumm (n+1)
    have hf := jetEval_formal_step q (sample (N+n)) a b c d w hw (hsumm n) hm
    simpa only [F, u, he] using hf
  have hFv (n : ℕ) : F c n+F d n*v n = (F a n+F b n*v n)*v (n+1) := by
    simpa only [F, v, Nat.add_assoc] using (hN (N+n) (Nat.le_add_right ..)).2.2.2.2.2
  have huniq := bounded_projective_orbit_unique (F a) (F b) (F c) (F d) u v δ hδ
    (fun n => (hN (N+n) (Nat.le_add_right ..)).1)
    (fun n => (hN (N+n) (Nat.le_add_right ..)).2.1)
    (fun n => (hN (N+n) (Nat.le_add_right ..)).2.2.1)
    hu (fun n => (hN (N+n) (Nat.le_add_right ..)).2.2.2.2.1) hFu hFv
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact huniq k

end Thin
