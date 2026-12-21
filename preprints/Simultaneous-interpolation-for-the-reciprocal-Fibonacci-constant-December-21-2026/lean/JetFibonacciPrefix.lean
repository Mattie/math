module

public import JetMappedUniform
public import JetFibonacciArithmetic
public import JetForward
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open Polynomial
open scoped PowerSeries goldenRatio

namespace FibFrame.Packed

open Thin

noncomputable def jetComplex (σ : GoldenField →+* ℝ) : GoldenField →+* ℂ :=
  Complex.ofRealHom.comp σ

theorem jetComplex_norm (σ : GoldenField →+* ℝ) (x : GoldenField) :
    ‖jetComplex σ x‖ = |σ x| := Complex.norm_real _

theorem jetExp_logPhi : Real.exp (Real.log φ) = φ := Real.exp_log Real.goldenRatio_pos

theorem jetExp_two_logPhi : Real.exp (2*Real.log φ) = φ^2 := by
  rw [show (2:ℝ)*Real.log φ = Real.log φ+Real.log φ by ring, Real.exp_add, jetExp_logPhi, pow_two]

private theorem jet_complex_uniform
    (reverse : Bool) (σ : GoldenField →+* ℝ) (q : GoldenField)
    (a b c d : GoldenField[X]) (w : GoldenField⟦X⟧)
    (hq : |σ q| = φ^2) (hdet : X^389 ∣ a*d-b*c) (hb : X ∣ b) (hd0 : d.coeff 0 ≠ 0)
    (hcoef : ∃ R > 0, ∀ i, |PowerSeries.coeff i (PowerSeries.map σ w)| ≤
      R^i*jetQuadraticWeight φ 389 i)
    (hw : (c : GoldenField⟦X⟧)+(d : GoldenField⟦X⟧)*w -
      ((a : GoldenField⟦X⟧)+(b : GoldenField⟦X⟧)*w)*PowerSeries.rescale q w = 0) :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ s ≥ S, ∀ x : ℂ,
      ‖x‖ ≤ Real.exp (-Real.log φ*s) →
      let n := jetStop s S
      let v (p : GoldenField[X]) (i : ℕ) := p.eval₂ (jetComplex σ)
        (jetPoint (jetComplex σ q) x i)
      ‖jetIterate (fun i => jetDirectionalAction reverse (v a i) (v b i) (v c i) (v d i))
        0 n (jetDirection reverse (jetAt (PowerSeries.map (jetComplex σ) w) 389 s (jetComplex σ q) x 0))‖ ≤
          B*Real.exp (-(Real.log φ*389)*s^2/4+C*s) := by
  obtain ⟨R,hR,hR'⟩ := hcoef
  exact jet_transfer_uniform_mapped reverse Complex.ofRealHom Complex.norm_real
    (jetComplex σ) q a b c d w (Real.log_pos Real.one_lt_goldenRatio) hR.le (by decide)
    (by rw [jetComplex_norm, hq, jetExp_two_logPhi]) hdet
    (X_pow_dvd_iff.mp (by simpa only [pow_one] using hb) 0 (by decide : 0 < 1)) hd0
    (fun i => by simpa only [jetComplex_norm, jetExp_logPhi, PowerSeries.coeff_map] using hR' i) hw

private theorem jet_x_dvd_of_pow {p : GoldenField[X]} {i : ℕ} (hi : 1 ≤ i)
    (hp : X^i ∣ p) : X ∣ p :=
  (by simpa only [pow_one] using (pow_dvd_pow (X : GoldenField[X]) hi) : X ∣ X^i).trans hp

theorem minusJet_reverse_prefix :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ s ≥ S, ∀ x : ℂ,
      ‖x‖ ≤ Real.exp (-Real.log φ*s) →
      let n := jetStop s S
      let v (p : GoldenField[X]) (i : ℕ) := p.eval₂ (jetComplex goldenEmbPlus)
        (jetPoint (jetComplex goldenEmbPlus jetTau) x i)
      ‖jetIterate (fun i => jetDirectionalAction true (v T.a i) (v T.b i) (v T.c i) (v T.d i))
        0 n (jetDirection true
          (jetAt (PowerSeries.map (jetComplex goldenEmbPlus) minusJet) 389 s
            (jetComplex goldenEmbPlus jetTau) x 0))‖ ≤ B*Real.exp (-(Real.log φ*389)*s^2/4+C*s) := by
  have hb := jet_x_dvd_of_pow (by decide : 1 ≤ 6) trailing_b
  have hc := jet_x_dvd_of_pow (by decide : 1 ≤ 7) trailing_c
  exact jet_complex_uniform true goldenEmbPlus jetTau T.a T.b T.c T.d minusJet
    minus_scale_large det_trailing hb trailing_d minusJet_other_quadratic
    (transferSlope_formal jetTau jetTau_pow_ne_one (by decide) hc hb det_trailing trailing_d)

theorem plusJet_reverse_prefix :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ s ≥ S, ∀ x : ℂ,
      ‖x‖ ≤ Real.exp (-Real.log φ*s) →
      let n := jetStop s S
      let v (p : GoldenField[X]) (i : ℕ) := p.eval₂ (jetComplex goldenEmbMinus)
        (jetPoint (jetComplex goldenEmbMinus jetTau⁻¹) x i)
      ‖jetIterate (fun i => jetDirectionalAction true
          (v reverseT.a i) (v reverseT.b i) (v reverseT.c i) (v reverseT.d i))
        0 n (jetDirection true
          (jetAt (PowerSeries.map (jetComplex goldenEmbMinus) plusJet) 389 s
            (jetComplex goldenEmbMinus jetTau⁻¹) x 0))‖ ≤ B*Real.exp (-(Real.log φ*389)*s^2/4+C*s) := by
  have hb := jet_x_dvd_of_pow (by decide : 1 ≤ 6) reverse_b
  have hc := jet_x_dvd_of_pow (by decide : 1 ≤ 7) reverse_c
  exact jet_complex_uniform true goldenEmbMinus jetTau⁻¹ reverseT.a reverseT.b reverseT.c reverseT.d
    plusJet plus_scale_large det_reverse_trailing hb reverse_d plusJet_other_quadratic
    (transferSlope_formal jetTau⁻¹ jetTau_inv_pow_ne_one (by decide) hc hb det_reverse_trailing reverse_d)

theorem forwardJet_prefix :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ s ≥ S, ∀ y : ℂ,
      ‖y‖ ≤ Real.exp (-Real.log φ*s) →
      let n := jetStop s S
      let q := jetComplex goldenEmbPlus jetTau
      let v (p : GoldenField[X]) (i : ℕ) := p.eval₂ (jetComplex goldenEmbPlus) (jetPoint q y (i+1))
      ‖jetIterate (fun i => jetMatrixAction (v reverseT.a i) (v reverseT.b i)
          (v reverseT.c i) (v reverseT.d i))
        0 n (jetDirection false
          (jetAt (PowerSeries.map (jetComplex goldenEmbPlus) forwardJet0) 389 s q y 0))‖ ≤
          B*Real.exp (-(Real.log φ*389)*s^2/4+C*s) := by
  have hb := jet_x_dvd_of_pow (by decide : 1 ≤ 7) reverse_c
  have hb' : X ∣ forwardPoly (-reverseT.c) := by
    have h := dvd_scaled_argument (J := 1) jetTau (p := -reverseT.c)
      (by simpa only [pow_one, dvd_neg, reverseT] using hb)
    simpa only [forwardPoly, pow_one] using h
  obtain ⟨S,B,C,hS,hB,hC,h⟩ := jet_complex_uniform false goldenEmbPlus jetTau
    (forwardPoly reverseT.a) (forwardPoly (-reverseT.c)) (forwardPoly (-reverseT.b))
    (forwardPoly reverseT.d) forwardJet0 minus_scale_large forward_det_order hb'
    forward_d_nonzero forwardJet0_quadratic forwardJet0_formal
  refine ⟨S,B,C,hS,hB,hC,fun s hs y hy => ?_⟩
  let σ := jetComplex goldenEmbPlus
  let q := σ jetTau
  have he (p : GoldenField[X]) (i : ℕ) :
      (forwardPoly p).eval₂ σ (jetPoint q y i) = p.eval₂ σ (jetPoint q y (i+1)) := by
    rw [forwardPoly, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, ← jetPoint_succ]
  simpa only [he, eval₂_neg, jetDirectionalAction, Bool.false_eq_true, ite_false, neg_neg, σ, q] using h s hs y hy

end FibFrame.Packed
