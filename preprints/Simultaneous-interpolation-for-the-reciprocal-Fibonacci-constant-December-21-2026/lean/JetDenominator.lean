module

public import JetRadius

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {K : Type*} [NormedField K]

theorem jet_polynomial_eval_order {p : K[X]} {x : K} {M : ℝ} {L k : ℕ}
    (hM : 0 ≤ M) (hx : ‖x‖ ≤ 1) (hdeg : p.natDegree ≤ L)
    (hcoef : ∀ i, ‖p.coeff i‖ ≤ M) (hord : X^k ∣ p) :
    ‖p.eval x‖ ≤ ((L : ℝ)+1)*M*‖x‖^k := by
  have h := polynomial_eval_tail (p := p) (x := x) (r := 1) zero_lt_one hx hM
    (fun i _ => scaledCoeff_of_uniform zero_le_one le_rfl hcoef i) hord
  rw [div_one] at h
  have hn : (p.natDegree : ℝ) ≤ L := by exact_mod_cast hdeg
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left hn 1) hM) (pow_nonneg (norm_nonneg _) _))

/-- A uniform lower bound on the projective denominator at small
arguments. Only the off-diagonal vanishing order one is used here. -/
theorem jet_denominator_lower (q : K) {b d : K[X]} (w : K⟦X⟧)
    {x : K} {κ R G s M : ℝ} {D j L : ℕ}
    (hκ : 0 < κ) (hR : 0 ≤ R) (hG : 1 ≤ G) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hrqG : R*‖q‖ ≤ G)
    (hx : ‖x‖ ≤ Real.exp (-κ*s)) (hsmall : G*Real.exp (-(κ*s)/2) ≤ 1)
    (hD : 0 < D) (hj : (j : ℝ) ≤ (D : ℝ)*s/2)
    (hb0 : b.coeff 0 = 0) (hb : b.natDegree ≤ L) (hd : d.natDegree ≤ L)
    (hB : ∀ i, ‖b.coeff i‖ ≤ M) (hD' : ∀ i, ‖d.coeff i‖ ≤ M)
    (hcoef : ∀ i, ‖PowerSeries.coeff i w‖ ≤ R^i*jetQuadraticWeight (Real.exp κ) D i)
    (hThreshold : ((L : ℝ)+1)*M*((D : ℝ)/κ+2)*Real.exp (-(κ*s)/2) ≤ ‖d.coeff 0‖/2) :
    ‖d.coeff 0‖/2 ≤ ‖d.eval x-b.eval x*(w.trunc j).eval (q*x)‖ := by
  let K₀ := ((L : ℝ)+1)*M
  let r := jetAuxRadius κ G s
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hG0 : 0 < G := lt_of_lt_of_le zero_lt_one hG
  have hr : 0 < r := jetAuxRadius_pos hG0
  have hx1 : ‖x‖ ≤ 1 := hx.trans (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hκ.le hs]))
  have hxr : ‖x‖ ≤ r := by
    apply hx.trans
    change Real.exp (-κ*s) ≤ Real.exp (-(κ*s)/2)/G
    apply (le_div_iff₀ hG0).mpr
    have hh := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (-(κ*s)/2)).le
    rw [mul_assoc, ← Real.exp_add, one_mul] at hh
    rw [show -(κ*s)/2 + -(κ*s)/2 = -κ*s by ring] at hh
    simpa only [mul_comm G] using hh
  have hφpow : (Real.exp κ)^(s/2)*r = G⁻¹ := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    unfold r jetAuxRadius
    rw [← mul_div_assoc, ← Real.exp_add,
      show κ*(s/2)+ -(κ*s)/2 = 0 by ring, Real.exp_zero, one_div]
  have hradius : R*(Real.exp κ)^(s/2)*(‖q‖*r) ≤ 1 := by
    rw [show R*(Real.exp κ)^(s/2)*(‖q‖*r) = (R*‖q‖)*((Real.exp κ)^(s/2)*r) by ring,
      hφpow, ← div_eq_mul_inv]
    exact (div_le_one hG0).mpr hrqG
  let p := (w.trunc j).comp (C q * X)
  have hp (i : ℕ) : scaledCoeff r p i ≤ 1 := by
    change scaledCoeff r ((w.trunc j).comp (C q * X)) i ≤ 1
    rw [scaledCoeff_scaled_argument]
    exact scaledCoeff_trunc_quad (Real.one_le_exp hκ.le) hR (mul_nonneg (norm_nonneg _) hr.le)
      hD hj hradius hcoef i
  have hpdeg : p.natDegree ≤ j := (natDegree_scaled_argument_le (w.trunc j) q).trans
    (natDegree_le_iff_degree_le.mpr (le_of_lt (PowerSeries.degree_trunc_lt w j)))
  have hpnorm : ‖(w.trunc j).eval (q*x)‖ ≤ (j : ℝ)+1 := by
    have h := polynomial_eval_tail (p := p) (k := 0) hr hxr zero_le_one
      (fun i _ => hp i) (by simp)
    simp only [pow_zero, mul_one] at h
    have he : p.eval x = (w.trunc j).eval (q*x) := by
      simp [p, eval_comp]
    rw [he] at h
    have hpd : (p.natDegree : ℝ) ≤ j := by exact_mod_cast hpdeg
    linarith only [h, hpd]
  have hbdiv : X^1 ∣ b := X_pow_dvd_iff.mpr fun n hn => by
    have hn' : n=0 := by omega
    simpa only [hn'] using hb0
  have hbsmall : ‖b.eval x‖ ≤ K₀*‖x‖ := by
    simpa only [K₀, pow_one] using jet_polynomial_eval_order hM hx1 hb hB hbdiv
  let e := d-C (d.coeff 0)
  have hediv : X^1 ∣ e := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    have hn' : n=0 := by omega
    simp [e, hn']
  have hedeg : e.natDegree ≤ L := by
    unfold e
    rw [← max_self L]
    exact natDegree_sub_le_of_le hd (by simp)
  have hecoeff (i : ℕ) : ‖e.coeff i‖ ≤ M := by
    by_cases hi : i = 0
    · subst i
      simpa [e] using hM
    · simp only [e, coeff_sub, coeff_C, ite_eq_right hi, sub_zero]
      exact hD' i
  have hesmall : ‖d.eval x-d.coeff 0‖ ≤ K₀*‖x‖ := by
    simpa only [e, K₀, eval_sub, eval_C, pow_one] using
      jet_polynomial_eval_order hM hx1 hedeg hecoeff hediv
  have hh : (j : ℝ)+2 ≤ ((D : ℝ)/κ+2)*Real.exp (κ*s/2) := by
    have h₁ := Real.add_one_le_exp (κ*s/2)
    have h₂ : 1 ≤ Real.exp (κ*s/2) := Real.one_le_exp (by positivity)
    have hpw := mul_le_mul_of_nonneg_left (show κ*s/2 ≤ Real.exp (κ*s/2) by linarith)
      (div_nonneg (Nat.cast_nonneg D) hκ.le)
    rw [show ((D : ℝ)/κ)*(κ*s/2) = (D : ℝ)*s/2 by field_simp] at hpw
    linarith
  have hcost : K₀*‖x‖*((j : ℝ)+2) ≤ ‖d.coeff 0‖/2 := by
    calc
      _ ≤ K₀*Real.exp (-κ*s)*(((D : ℝ)/κ+2)*Real.exp (κ*s/2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx hK₀) hh (by positivity) (by positivity)
      _ = K₀*((D : ℝ)/κ+2)*Real.exp (-(κ*s)/2) := by
        rw [show K₀*Real.exp (-κ*s)*(((D : ℝ)/κ+2)*Real.exp (κ*s/2)) =
          (K₀*((D : ℝ)/κ+2))*(Real.exp (-κ*s)*Real.exp (κ*s/2)) by ring, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := hThreshold
  have hbprod : ‖b.eval x*(w.trunc j).eval (q*x)‖ ≤ K₀*‖x‖*((j : ℝ)+1) := by
    rw [norm_mul]
    exact mul_le_mul hbsmall hpnorm (norm_nonneg _) (by positivity)
  let t := b.eval x*(w.trunc j).eval (q*x)
  have htri : ‖d.coeff 0‖ ≤ ‖d.eval x-t‖+‖d.eval x-d.coeff 0‖+‖t‖ := by
    have h := norm_add_le (d.eval x-t) (t-(d.eval x-d.coeff 0))
    have h' := norm_sub_le t (d.eval x-d.coeff 0)
    rw [show (d.eval x-t)+(t-(d.eval x-d.coeff 0)) = d.coeff 0 by ring] at h
    linarith
  change ‖d.coeff 0‖/2 ≤ ‖d.eval x-t‖
  change ‖t‖ ≤ _ at hbprod
  linarith only [htri, hbprod, hesmall, hcost]

end Thin
