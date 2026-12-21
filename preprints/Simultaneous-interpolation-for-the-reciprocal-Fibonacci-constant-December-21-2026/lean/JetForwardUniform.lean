module

public import JetForwardResidual
public import JetThreshold

@[expose] public section

open Polynomial
open scoped PowerSeries

namespace Thin

variable {F : Type*} [NormedField F] [CompleteSpace F]

theorem forward_change_uniform (w z₀ z : F⟦X⟧) {R κ : ℝ} {D : ℕ}
    (hR : 0 ≤ R) (hκ : 0 < κ) (hD : 0 < D)
    (hw : ∀ i, ‖PowerSeries.coeff i w‖ ≤ R^i)
    (hw0 : PowerSeries.constantCoeff w = 0)
    (hz₀ : ∀ i, ‖PowerSeries.coeff i z₀‖ ≤ R^i*jetQuadraticWeight (Real.exp κ) D i)
    (hz : ∀ i, ‖PowerSeries.coeff i z‖ ≤ R^i*jetQuadraticWeight (Real.exp κ) D i)
    (h : z*(1-w*z₀) = z₀) :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ s ≥ S, ∀ x : F, ‖x‖ ≤ Real.exp (-κ*s) →
      let m := jetCut D s 0
      let W := jetEval w x
      let p₀ := (z₀.trunc m).eval x
      let p := (z.trunc m).eval x
      ‖W‖ ≤ 1 ∧ (1/2:ℝ) ≤ ‖1-W*p₀‖ ∧
        ‖p*(1-W*p₀)-p₀‖ ≤ B*Real.exp (-(κ*D)*s^2/4+C*s) := by
  let G := max 1 (8*R)
  have hG : 1 ≤ G := le_max_left .. 
  have hG0 : 0 < G := zero_lt_one.trans_le hG
  have hGR : 8*R ≤ G := le_max_right ..
  have hRG : R ≤ G := by linarith
  obtain ⟨S,hS,hsmall,_,_⟩ := jet_choose_threshold (κ := κ) (A := 1) (Q := 0)
    (δ := 1) (C := 0) hκ one_pos hG le_rfl one_pos
  let C := ((D:ℝ)*Real.log G+κ)/2+5*D
  have hC : 0 ≤ C := by
    dsimp [C]
    have := Real.log_nonneg hG
    positivity
  refine ⟨S,5*Real.exp 3,C,hS,by positivity,hC,fun s hs x hx => ?_⟩
  have hs0 : 0 ≤ s := by linarith
  let m := jetCut D s 0
  let r := jetAuxRadius κ G s
  have hr : 0 < r := jetAuxRadius_pos hG0
  have hsmall' : G*Real.exp (-(κ*s)/2) ≤ 1 := by
    apply le_trans _ hsmall
    gcongr
  have hx' : ‖x‖ ≤ r := by
    apply hx.trans
    change Real.exp (-κ*s) ≤ Real.exp (-(κ*s)/2)/G
    apply (le_div_iff₀ hG0).mpr
    have hh := mul_le_mul_of_nonneg_right hsmall' (Real.exp_pos (-(κ*s)/2)).le
    rw [mul_assoc, ← Real.exp_add, one_mul] at hh
    rw [show -(κ*s)/2 + -(κ*s)/2 = -κ*s by ring] at hh
    simpa only [mul_comm G] using hh
  have hExp : Real.exp (-(κ*s)/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hκ.le hs0])
  have hArg : R*Real.exp (-(κ*s)/2) ≤ 1/8 := by
    have hh := mul_le_mul_of_nonneg_right hGR (Real.exp_pos (-(κ*s)/2)).le
    linarith only [hh, hsmall']
  have hRx : R*‖x‖ ≤ 1/8 := by
    apply le_trans (mul_le_mul_of_nonneg_left (hx.trans ?_) hR) hArg
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hκ.le hs0])
  have hKr := jetCut_bounds D (i := 0) (by simpa using hs0)
  have hk₀ : (D:ℝ)*s/2-1 ≤ m := by simpa only [Nat.cast_zero, mul_zero, sub_zero, m] using hKr.1
  have hk₁ : (m : ℝ) ≤ (D:ℝ)*s/2 := by simpa only [Nat.cast_zero, mul_zero, sub_zero, m] using hKr.2
  have hRr : R*r ≤ 1 := by
    dsimp [r,jetAuxRadius]
    rw [← mul_div_assoc]
    exact (div_le_one hG0).mpr ((mul_le_of_le_one_right hR hExp).trans hRG)
  have hrad : R*(Real.exp κ)^(s/2)*r ≤ 1 := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    dsimp [r,jetAuxRadius]
    rw [mul_assoc, ← mul_div_assoc, ← Real.exp_add, show κ*(s/2)+ -(κ*s)/2=0 by ring,
      Real.exp_zero, mul_one_div]
    exact (div_le_one hG0).mpr hRG
  have hwr (i : ℕ) : ‖PowerSeries.coeff i w‖ ≤ R^i*jetQuadraticWeight (Real.exp κ) D i :=
    (hw i).trans (le_mul_of_one_le_right (pow_nonneg hR _) (Real.one_le_rpow (Real.one_le_exp hκ.le) (by
      positivity)))
  have hscale (f : F⟦X⟧) (hf : ∀ i, ‖PowerSeries.coeff i f‖ ≤ R^i*jetQuadraticWeight (Real.exp κ) D i) :=
    scaledCoeff_trunc_quad (Real.one_le_exp hκ.le) hR hr.le hD hk₁ hrad hf
  have hres := forward_changed_eval_residual w z₀ z m hR hr hx'
    (hRx.trans (by norm_num)) hRr hw (hscale w hwr) (hscale z hz) (hscale z₀ hz₀) h
  have hratio := jetAuxRatio_bound hκ.le hG hs0 hx hk₀ hk₁
  let V := 3*(m : ℝ)+1
  have hV1 : 1 ≤ V := by dsimp [V]; linarith only [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  have hV : V ≤ Real.exp ((3:ℝ)*D*s/2+1) := by
    have hh := Real.add_one_le_exp ((3:ℝ)*D*s/2+1)
    dsimp [V]
    linarith
  have hPoly : V*(V^2+2)+2*((m:ℝ)+1)^2 ≤ 5*V^3 := by
    have hVm : (m:ℝ)+1 ≤ V := by dsimp [V]; linarith only [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
    have hsq : ((m:ℝ)+1)^2 ≤ V^2 := pow_le_pow_left₀ (by positivity) hVm _
    have h1 := mul_le_mul_of_nonneg_left hV1 (by positivity : 0 ≤ V^2)
    have h2 := mul_le_mul_of_nonneg_left hV1 (by positivity : 0 ≤ V)
    nlinarith only [hV1, hsq, h1, h2]
  have hCauchy : V^3 ≤ Real.exp (3+5*(D:ℝ)*s) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hV1) hV 3).trans ?_
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have := mul_nonneg (Nat.cast_nonneg D : 0 ≤ (D:ℝ)) hs0
    norm_num
    linarith
  have hres' : _ ≤ 5*Real.exp 3*Real.exp (-(κ*(D:ℝ))*s^2/4+C*s) :=
    hres.trans ((mul_le_mul (hPoly.trans (mul_le_mul_of_nonneg_left hCauchy (by norm_num)))
      hratio (pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _) (by positivity)).trans_eq (by
        dsimp [C]
        simp only [mul_assoc, ← Real.exp_add]
        congr 2
        ring))
  have hwTail := jetEval_tail (p := w) (M := 1) (J := 1) zero_le_one hR
    (fun i => by simpa only [one_mul] using hw i)
        (fun i hi => by
      have h0 : i=0 := by omega
      rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0])
    (hRx.trans_lt (by norm_num : (1:ℝ)/8 < 1))
  have hW : ‖jetEval w x‖ ≤ 1/4 := by
    refine hwTail.trans ((div_le_iff₀ (by linarith : 0 < 1-R*‖x‖)).mpr ?_)
    simp only [one_mul, pow_one]
    linarith
  have hsmallRadius : R*(Real.exp κ)^(s/2)*‖x‖ ≤ 1/8 := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
    rw [mul_assoc, ← Real.exp_add, show κ*(s/2)+ -κ*s = -(κ*s)/2 by ring]
    exact hArg
  have hp₀ : ‖(z₀.trunc m).eval x‖ ≤ 2 := by
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    have hterm (i : ℕ) (hi : i ∈ Finset.range ((z₀.trunc m).natDegree+1)) :
        ‖(z₀.trunc m).coeff i*x^i‖ ≤ (1/8:ℝ)^i := by
      rw [norm_mul, norm_pow, PowerSeries.coeff_trunc]
      split_ifs with him
      · have hidx : (i : ℝ) ≤ D*s/2 := (Nat.cast_le.mpr him.le).trans hk₁
        have hWgt : jetQuadraticWeight (Real.exp κ) D i ≤ ((Real.exp κ)^(s/2))^i := by
          rw [jetQuadraticWeight, ← Real.rpow_mul_natCast (Real.exp_pos κ).le]
          apply Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp hκ.le)
          have hD' : 0 < (D:ℝ) := by positivity
          apply (div_le_iff₀ hD').mpr
          nlinarith only [mul_le_mul_of_nonneg_right hidx (Nat.cast_nonneg i : 0 ≤ (i:ℝ))]
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWgt (pow_nonneg hR i))
          (pow_nonneg (norm_nonneg x) i)
        exact (mul_le_mul_of_nonneg_right (hz₀ i) (pow_nonneg (norm_nonneg x) i)).trans
          (h.trans (by rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsmallRadius _))
      · simp only [norm_zero, zero_mul]
        positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    have hsum := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/8) (by norm_num)).sum_le_tsum
      (Finset.range ((z₀.trunc m).natDegree+1)) (fun i _ => pow_nonneg (by norm_num : 0 ≤ (1:ℝ)/8) i)
    exact hsum.trans (by rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/8) (by norm_num)]; norm_num)
  refine ⟨hW.trans (by norm_num), ?_, hres'⟩
  have hMul : ‖jetEval w x*(z₀.trunc m).eval x‖ ≤ 1/2 := by
    rw [norm_mul]
    nlinarith only [mul_le_mul hW hp₀ (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ)/4)]
  have htri := norm_sub_norm_le (1:F) (jetEval w x*(z₀.trunc m).eval x)
  rw [norm_one] at htri
  linarith

end Thin
