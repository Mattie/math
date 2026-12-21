module

public import JetRadius
public import JetWeightAlgebra

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {K : Type*} [NormedField K] [CompleteSpace K]

theorem jetEval_sub_trunc_tail {w : K⟦X⟧} {x : K} {R : ℝ} (m : ℕ)
    (hR : 0 ≤ R) (hw : ∀ n, ‖PowerSeries.coeff n w‖ ≤ R^n)
    (hx : R*‖x‖ ≤ 1/2) :
    ‖jetEval w x-(w.trunc m).eval x‖ ≤ 2*(R*‖x‖)^m := by
  let p := w.trunc m
  let v := w-(p : K⟦X⟧)
  have hx' : R*‖x‖ < 1 := hx.trans_lt (by norm_num)
  have hco (i : ℕ) : PowerSeries.coeff i v =
      if i < m then 0 else PowerSeries.coeff i w := by
    change PowerSeries.coeff i (w-((w.trunc m : K[X]) : K⟦X⟧)) = _
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs <;> simp
  have hbound (i : ℕ) : ‖PowerSeries.coeff i v‖ ≤ 1*R^i := by
    rw [hco]
    split_ifs
    · simpa only [norm_zero, one_mul] using pow_nonneg hR i
    · simpa only [one_mul] using hw i
  have hzero (i : ℕ) (hi : i < m) : PowerSeries.coeff i v = 0 := by simp [hco, hi]
  have htail := jetEval_tail (M := 1) zero_le_one hR hbound hzero hx'
  have hs := jet_summable_of_geometric (M := 1) hR (fun n => by simpa only [one_mul] using hw n) hx'
  have he : jetEval v x = jetEval w x-p.eval x :=
    (jetEval_sub hs (jet_summable_polynomial p x)).trans (by rw [jetEval_polynomial])
  change ‖jetEval w x-p.eval x‖ ≤ _
  rw [← he]
  refine htail.trans ((div_le_iff₀ (sub_pos.mpr hx')).mpr ?_)
  rw [one_mul]
  have hh : 1 ≤ 2*(1-R*‖x‖) := by linarith
  have h := mul_le_mul_of_nonneg_right hh (pow_nonneg (mul_nonneg hR (norm_nonneg x)) m)
  linarith only [h]

omit [CompleteSpace K] in private theorem trunc_mul_congr {p q p' q' : K⟦X⟧} {m : ℕ}
    (hp : p.trunc m = p'.trunc m) (hq : q.trunc m = q'.trunc m) :
    (p*q).trunc m = (p'*q').trunc m := by
  rw [← PowerSeries.trunc_trunc_mul_trunc p q, hp, hq, PowerSeries.trunc_trunc_mul_trunc]

omit [CompleteSpace K] in
theorem forward_changed_trunc_residual (w z₀ z : K⟦X⟧) (m : ℕ)
    (h : z*(1-w*z₀) = z₀) :
    X^m ∣ (z.trunc m)*(1-(w.trunc m)*(z₀.trunc m))-z₀.trunc m := by
  let p := (z.trunc m)*(1-(w.trunc m)*(z₀.trunc m))-z₀.trunc m
  let w' : K⟦X⟧ := (w.trunc m : K[X])
  let z' : K⟦X⟧ := (z.trunc m : K[X])
  let z₀' : K⟦X⟧ := (z₀.trunc m : K[X])
  have hw' : w'.trunc m = w.trunc m := PowerSeries.trunc_trunc w
  have hz' : z'.trunc m = z.trunc m := PowerSeries.trunc_trunc z
  have hz₀' : z₀'.trunc m = z₀.trunc m := PowerSeries.trunc_trunc z₀
  have hmid : (1-w'*z₀').trunc m = (1-w*z₀).trunc m := by
    rw [PowerSeries.trunc_sub, PowerSeries.trunc_sub, trunc_mul_congr hw' hz₀']
  have hpoly : (p : K⟦X⟧) = z'*(1-w'*z₀')-z₀' := by
    simp [p,w',z',z₀']
  have hz0 : (p : K⟦X⟧).trunc m = 0 := by
    rw [hpoly, PowerSeries.trunc_sub, trunc_mul_congr hz' hmid, h, hz₀', sub_self]
  apply X_pow_dvd_iff.mpr
  intro i hi
  simpa only [PowerSeries.coeff_trunc, ite_eq_left hi, Polynomial.coeff_coe, coeff_zero] using
    congrArg (fun p : K[X] => p.coeff i) hz0

/-- Replacing the formal coordinate change by the evaluated convergent
slope costs another residual at the same truncation depth. -/
theorem forward_changed_eval_residual (w z₀ z : K⟦X⟧) {x : K} {R r : ℝ} (m : ℕ)
    (hR : 0 ≤ R) (hr : 0 < r) (hx : ‖x‖ ≤ r) (hRx : R*‖x‖ ≤ 1/2) (hRr : R*r ≤ 1)
    (hw : ∀ n, ‖PowerSeries.coeff n w‖ ≤ R^n)
    (hwScale : ∀ i, scaledCoeff r (w.trunc m) i ≤ 1)
    (hzScale : ∀ i, scaledCoeff r (z.trunc m) i ≤ 1)
    (hz₀Scale : ∀ i, scaledCoeff r (z₀.trunc m) i ≤ 1)
    (h : z*(1-w*z₀) = z₀) :
    ‖(z.trunc m).eval x*(1-jetEval w x*(z₀.trunc m).eval x)-(z₀.trunc m).eval x‖ ≤
      (((3*(m : ℝ)+1)*((3*(m : ℝ)+1)^2+2))+2*((m : ℝ)+1)^2)*(‖x‖/r)^m := by
  let w' := w.trunc m
  let z' := z.trunc m
  let z₀' := z₀.trunc m
  let p := z'*(1-w'*z₀')-z₀'
  let U := ‖x‖/r
  have hU : 0 ≤ U := div_nonneg (norm_nonneg _) hr.le
  have hpdiv : X^m ∣ p := forward_changed_trunc_residual w z₀ z m h
  have hdeg₀ : w'.natDegree ≤ m := natDegree_le_iff_degree_le.mpr (PowerSeries.degree_trunc_lt w m).le
  have hdeg₁ : z'.natDegree ≤ m := natDegree_le_iff_degree_le.mpr (PowerSeries.degree_trunc_lt z m).le
  have hdeg₂ : z₀'.natDegree ≤ m := natDegree_le_iff_degree_le.mpr (PowerSeries.degree_trunc_lt z₀ m).le
  have hM (i : ℕ) : scaledCoeff r (w'*z₀') i ≤ (i:ℝ)+1 := by
    simpa only [mul_one] using scaledCoeff_mul_le hr.le zero_le_one w' z₀' i
      (fun j _ => hwScale j) (fun j _ => hz₀Scale j)
  have hpcoef (i : ℕ) : scaledCoeff r p i ≤ ((i:ℝ)+1)^2+2 := by
    change scaledCoeff r (z'*(1-w'*z₀')-z₀') i ≤ _
    rw [mul_sub, mul_one]
    have hprod := scaledCoeff_mul_le hr.le (show 0 ≤ (i:ℝ)+1 by positivity) z' (w'*z₀') i
      (fun j _ => hzScale j) (fun j hj => (hM j).trans (by exact_mod_cast Nat.succ_le_succ hj))
    have htriangle₁ := scaledCoeff_sub_le hr.le z' (z'*(w'*z₀')) i
    have htriangle₂ := scaledCoeff_sub_le hr.le (z'-z'*(w'*z₀')) z₀' i
    linarith only [hprod, htriangle₁, htriangle₂, hzScale i, hz₀Scale i]
  have hdeg : p.natDegree ≤ 3*m := by
    have hp₁ : (w'*z₀').natDegree ≤ m+m := (natDegree_mul_le ..).trans (Nat.add_le_add hdeg₀ hdeg₂)
    have hsub : (1-w'*z₀').natDegree ≤ m+m := by
      rw [← max_self (m+m)]
      exact natDegree_sub_le_of_le (by simp) hp₁
    have hp₀ : (z'*(1-w'*z₀')).natDegree ≤ m+(m+m) :=
      (natDegree_mul_le ..).trans (Nat.add_le_add hdeg₁ hsub)
    have ht : m+(m+m) = 3*m := by omega
    unfold p
    rw [← ht, ← max_self (m+(m+m))]
    exact natDegree_sub_le_of_le hp₀ (hdeg₂.trans (Nat.le_add_right ..))
  have hpr : ‖p.eval x‖ ≤ (3*(m : ℝ)+1)*((3*(m : ℝ)+1)^2+2)*U^m := by
    have hcoe (i : ℕ) (hi : i ≤ p.natDegree) :
        scaledCoeff r p i ≤ (3*(m : ℝ)+1)^2+2 := by
      have h' : (i : ℝ) ≤ 3*(m : ℝ) := by exact_mod_cast hi.trans hdeg
      exact (hpcoef i).trans (add_le_add_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) 2)
    have h := polynomial_eval_tail hr hx (by positivity) hcoe hpdiv
    have hdd : (p.natDegree : ℝ) ≤ 3*(m : ℝ) := by exact_mod_cast hdeg
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add_left hdd 1) (by positivity)) (pow_nonneg hU _))
  have heval (t : K[X]) (hd : t.natDegree ≤ m) (hs : ∀ i, scaledCoeff r t i ≤ 1) :
      ‖t.eval x‖ ≤ (m : ℝ)+1 := by
    have h := polynomial_eval_tail (p := t) (k := 0) hr hx zero_le_one
      (fun i _ => hs i) (by simp)
    have h' : ‖t.eval x‖ ≤ (t.natDegree : ℝ)+1 := by simpa only [pow_zero, mul_one] using h
    exact h'.trans (add_le_add_left (by exact_mod_cast hd) 1)
  have hRpow : (R*‖x‖)^m ≤ U^m := by
    apply pow_le_pow_left₀ (mul_nonneg hR (norm_nonneg _))
    change R*‖x‖ ≤ ‖x‖/r
    apply (le_div_iff₀ hr).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hRr) (norm_nonneg x)]
  have hdiff : ‖jetEval w x-w'.eval x‖ ≤ 2*U^m :=
    (jetEval_sub_trunc_tail m hR hw hRx).trans (mul_le_mul_of_nonneg_left hRpow (by norm_num))
  change ‖z'.eval x*(1-jetEval w x*z₀'.eval x)-z₀'.eval x‖ ≤ _
  rw [show z'.eval x*(1-jetEval w x*z₀'.eval x)-z₀'.eval x =
      p.eval x - (z'.eval x*z₀'.eval x)*(jetEval w x-w'.eval x) by
        simp only [p, eval_sub, eval_mul, eval_one]; ring]
  have hProd : ‖(z'.eval x*z₀'.eval x)*(jetEval w x-w'.eval x)‖ ≤ ((m:ℝ)+1)^2*(2*U^m) := by
    simp only [norm_mul, pow_two]
    exact mul_le_mul (mul_le_mul (heval z' hdeg₁ hzScale) (heval z₀' hdeg₂ hz₀Scale)
      (norm_nonneg _) (by positivity)) hdiff (norm_nonneg _) (by positivity)
  refine ((norm_sub_le ..).trans (add_le_add hpr hProd)).trans_eq ?_
  change _ = _ * U^m
  ring

end Thin
