module

public import JetResidueEval

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {K : Type*} [NormedField K]

noncomputable def jetAuxRadius (κ G s : ℝ) : ℝ := Real.exp (-(κ*s)/2)/G

theorem jetAuxRadius_pos {κ G s : ℝ} (hG : 0 < G) : 0 < jetAuxRadius κ G s :=
  div_pos (Real.exp_pos _) hG

theorem jetAuxRatio_bound {κ G s : ℝ} {D k : ℕ} {x : K}
    (hκ : 0 ≤ κ) (hG : 1 ≤ G) (hs : 0 ≤ s) (hx : ‖x‖ ≤ Real.exp (-κ*s))
    (hk₀ : (D : ℝ)*s/2-1 ≤ k) (hk₁ : (k : ℝ) ≤ (D : ℝ)*s/2) :
    (‖x‖/jetAuxRadius κ G s)^k ≤
      Real.exp (-(κ*D)*s^2/4+((D : ℝ)*Real.log G+κ)*s/2) := by
  have hG0 : 0 < G := lt_of_lt_of_le zero_lt_one hG
  have hr := jetAuxRadius_pos (κ := κ) (s := s) hG0
  have heq : Real.exp (-κ*s)/jetAuxRadius κ G s = Real.exp (Real.log G-κ*s/2) := by
    rw [jetAuxRadius, div_div_eq_mul_div, mul_comm, mul_div_assoc]
    calc
      _ = Real.exp (Real.log G) * Real.exp ((-κ*s) - (-(κ*s)/2)) := by rw [Real.exp_log hG0, Real.exp_sub]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hratio : ‖x‖/jetAuxRadius κ G s ≤ Real.exp (Real.log G-κ*s/2) :=
    heq ▸ div_le_div_of_nonneg_right hx hr.le
  refine (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hr.le) hratio _).trans ?_
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right hk₁ (Real.log_nonneg hG)
  have h₀ := mul_le_mul_of_nonneg_right hk₀ (mul_nonneg hκ hs)
  linarith only [h₁, h₀]

theorem scaledCoeff_of_uniform {p : K[X]} {r M : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (h : ∀ i, ‖p.coeff i‖ ≤ M) (n : ℕ) : scaledCoeff r p n ≤ M :=
  (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr₀ hr₁)).trans (h n)

theorem truncated_transfer_residual_exp (q : K) {a b c d : K[X]} (w : K⟦X⟧)
    {x : K} {κ R G s M : ℝ} {D j k L : ℕ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hG : 1 ≤ G) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hrG : R ≤ G) (hrqG : R*‖q‖ ≤ G)
    (hx : ‖x‖ ≤ Real.exp (-κ*s)) (hsmall : G*Real.exp (-(κ*s)/2) ≤ 1)
    (hD : 0 < D) (hDj : D ≤ k) (hjk : j ≤ k) (hcount : k ≤ D+j)
    (hk₀ : (D : ℝ)*s/2-1 ≤ k) (hk₁ : (k : ℝ) ≤ (D : ℝ)*s/2)
    (hdet : X^D ∣ a*d-b*c) (hb0 : b.coeff 0 = 0) (hd0 : d.coeff 0 ≠ 0)
    (ha : a.natDegree ≤ L) (hb : b.natDegree ≤ L) (hc : c.natDegree ≤ L) (hd : d.natDegree ≤ L)
    (hA : ∀ i, ‖a.coeff i‖ ≤ M) (hB : ∀ i, ‖b.coeff i‖ ≤ M)
    (hC : ∀ i, ‖c.coeff i‖ ≤ M) (hD' : ∀ i, ‖d.coeff i‖ ≤ M)
    (hcoef : ∀ i, ‖PowerSeries.coeff i w‖ ≤ R^i*jetQuadraticWeight (Real.exp κ) D i)
    (hw : (c : K⟦X⟧)+(d : K⟦X⟧)*w -
      ((a : K⟦X⟧)+(b : K⟦X⟧)*w)*PowerSeries.rescale q w = 0) :
    ‖(twoJetResidual q a b c d (w.trunc k) (w.trunc j)).eval x‖ ≤
      (M*Real.exp (3*((L : ℝ)+2))) *
      Real.exp (-(κ*D)*s^2/4 + (((D : ℝ)*Real.log G+κ)/2+3*D)*s) := by
  let r := jetAuxRadius κ G s
  have hG0 : 0 < G := lt_of_lt_of_le zero_lt_one hG
  have hr : 0 < r := jetAuxRadius_pos hG0
  have hr1 : r ≤ 1 := by
    unfold r jetAuxRadius
    apply (div_le_one hG0).mpr
    exact (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hκ hs])).trans hG
  have hx' : ‖x‖ ≤ r := by
    apply hx.trans
    change Real.exp (-κ*s) ≤ Real.exp (-(κ*s)/2)/G
    apply (le_div_iff₀ hG0).mpr
    have hh := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (-(κ*s)/2)).le
    rw [mul_assoc, ← Real.exp_add, one_mul] at hh
    rw [show -(κ*s)/2 + -(κ*s)/2 = -κ*s by ring] at hh
    simpa only [mul_comm G] using hh
  have hφpow : (Real.exp κ)^(s/2) * r = G⁻¹ := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    unfold r jetAuxRadius
    rw [← mul_div_assoc, ← Real.exp_add,
      show κ*(s/2) + -(κ*s)/2 = 0 by ring, Real.exp_zero, one_div]
  have hr₀ : R*(Real.exp κ)^(s/2)*r ≤ 1 := by
    rw [mul_assoc, hφpow, ← div_eq_mul_inv]
    exact (div_le_one hG0).mpr hrG
  have hr₁ : R*(Real.exp κ)^(s/2)*(‖q‖*r) ≤ 1 := by
    rw [show R*(Real.exp κ)^(s/2)*(‖q‖*r) = (R*‖q‖)*((Real.exp κ)^(s/2)*r) by ring,
      hφpow, ← div_eq_mul_inv]
    exact (div_le_one hG0).mpr hrqG
  have hmain := truncated_transfer_residual q w (Real.one_le_exp hκ) hR hr hx' hM
    hD hDj hjk hcount hk₁ hr₀ hr₁ hdet hb0 hd0 ha hb hc hd
    (scaledCoeff_of_uniform hr.le hr1 hA) (scaledCoeff_of_uniform hr.le hr1 hB)
    (scaledCoeff_of_uniform hr.le hr1 hC) (scaledCoeff_of_uniform hr.le hr1 hD') hcoef hw
  have hratio := jetAuxRatio_bound hκ hG hs hx hk₀ hk₁
  let V := (L : ℝ)+(D : ℝ)*s+2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hs₁ : (L : ℝ)+2*k+2 ≤ Real.exp V := by
    have hh := Real.add_one_le_exp V
    dsimp [V] at hh
    linarith only [hh, hk₁]
  have hs₀ : (L : ℝ)+2*k+1 ≤ Real.exp V := by linarith
  have hPref : ((L : ℝ)+2*k+1)*(M*((L : ℝ)+2*k+2)^2) ≤ M*Real.exp (3*V) := by
    calc
      _ ≤ Real.exp V*(M*(Real.exp V)^2) := mul_le_mul hs₀
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs₁ 2) hM)
        (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [show (3:ℝ)*V = (3:ℕ)*V by norm_num, Real.exp_natCast_mul]; ring
  refine hmain.trans ((mul_le_mul hPref hratio (pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _) 
    (mul_nonneg hM (Real.exp_pos _).le)).trans_eq ?_)
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  dsimp [V]
  ring

end Thin
