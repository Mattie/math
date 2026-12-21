module

public import JetFactorBounds

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

theorem jet_choose_threshold {κ A G Q δ C : ℝ}
    (hκ : 0 < κ) (hA : 0 < A) (hG : 1 ≤ G) (_hQ : 0 ≤ Q)
    (hδ : 0 < δ) :
    ∃ S : ℝ, 2 ≤ S ∧ G*Real.exp (-(κ*S)/2) ≤ 1 ∧
      Q*Real.exp (-(κ*S)/2) ≤ δ ∧ 4*(A+C) ≤ A*S := by
  let H := max G (Q/δ)
  have hH : 1 ≤ H := hG.trans (le_max_left _ _)
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  let S := max 2 (max (2*Real.log H/κ) (4*(A+C)/A))
  have hS₂ : 2 ≤ S := le_max_left _ _
  have hSlog : 2*Real.log H/κ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hSA : 4*(A+C)/A ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hlog : Real.log H ≤ κ*S/2 := by
    have h := (div_le_iff₀ hκ).mp hSlog
    linarith
  have hExp : Real.exp (-(κ*S)/2) ≤ H⁻¹ := by
    rw [← Real.exp_log hH0, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hQH : Q ≤ H*δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  refine ⟨S, hS₂, ?_, ?_, ?_⟩
  · calc
      _ ≤ H * H⁻¹ := mul_le_mul (le_max_left _ _) hExp (Real.exp_pos _).le hH0.le
      _ = 1 := mul_inv_cancel₀ hH0.ne'
  · calc
      _ ≤ (H*δ)*H⁻¹ := mul_le_mul hQH hExp (Real.exp_pos _).le (mul_nonneg hH0.le hδ.le)
      _ = δ := by rw [mul_right_comm, mul_inv_cancel₀ hH0.ne', one_mul]
  · simpa only [mul_comm S A] using (div_le_iff₀ hA).mp hSA

variable {K : Type*} [NormedField K]

theorem jet_trunc_eval_bound (w : K⟦X⟧) {x : K} {κ R G s : ℝ} {D k : ℕ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hG : 1 ≤ G) (hrG : R ≤ G)
    (hx : ‖x‖ ≤ Real.exp (-κ*s)) (hsmall : G*Real.exp (-(κ*s)/2) ≤ 1)
    (hD : 0 < D) (hk : (k : ℝ) ≤ (D : ℝ)*s/2)
    (hw : ∀ i, ‖PowerSeries.coeff i w‖ ≤ R^i*jetQuadraticWeight (Real.exp κ) D i) :
    ‖(w.trunc k).eval x‖ ≤ (k : ℝ)+1 := by
  let r := jetAuxRadius κ G s
  have hG0 : 0 < G := zero_lt_one.trans_le hG
  have hr : 0 < r := jetAuxRadius_pos hG0
  have hx' : ‖x‖ ≤ r := by
    apply hx.trans
    change Real.exp (-κ*s) ≤ Real.exp (-(κ*s)/2)/G
    apply (le_div_iff₀ hG0).mpr
    have hh := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (-(κ*s)/2)).le
    rw [mul_assoc, ← Real.exp_add, one_mul] at hh
    rw [show -(κ*s)/2 + -(κ*s)/2 = -κ*s by ring] at hh
    simpa only [mul_comm G] using hh
  have hRadius : R*(Real.exp κ)^(s/2)*r ≤ 1 := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    unfold r jetAuxRadius
    rw [mul_assoc, ← mul_div_assoc, ← Real.exp_add,
      show κ*(s/2)+ -(κ*s)/2 = 0 by ring, Real.exp_zero, mul_one_div]
    exact (div_le_one hG0).mpr hrG
  have hp := scaledCoeff_trunc_quad (Real.one_le_exp hκ) hR hr.le hD hk hRadius hw
  have h := polynomial_eval_tail (p := w.trunc k) (k := 0) hr hx' zero_le_one
    (fun i _ => hp i) (by simp)
  have hd : (w.trunc k).natDegree ≤ k :=
    natDegree_le_iff_degree_le.mpr (PowerSeries.degree_trunc_lt w k).le
  have hdd : ((w.trunc k).natDegree : ℝ) ≤ k := by exact_mod_cast hd
  have h' : ‖(w.trunc k).eval x‖ ≤ ((w.trunc k).natDegree : ℝ)+1 := by
    simpa only [pow_zero, mul_one] using h
  exact h'.trans (add_le_add_left hdd 1)

end Thin
