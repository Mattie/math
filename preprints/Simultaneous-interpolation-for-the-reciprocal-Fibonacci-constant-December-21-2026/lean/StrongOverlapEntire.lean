module

public import StrongOverlapGaussian

@[expose] public section

open Polynomial
open scoped PowerSeries goldenRatio

namespace FibFrame.Packed
open Thin

theorem plusJet_entire_overlap :
    ∃ (A : ℝ) (B C : ℝ⟦X⟧), 0 ≤ A ∧ PowerSeries.coeff 0 B = 1 ∧
      C = PowerSeries.map goldenEmbPlus plusJet * B ∧
      ∀ n, ‖PowerSeries.coeff n B‖ ≤ overlapGaussian (Real.log φ) A 578 n ∧
        ‖PowerSeries.coeff n C‖ ≤ overlapGaussian (Real.log φ) A 578 n := by
  let a := reverseT.a.map goldenEmbPlus
  let b := reverseT.b.map goldenEmbPlus
  let c := reverseT.c.map goldenEmbPlus
  let d := reverseT.d.map goldenEmbPlus
  let q := goldenEmbPlus jetTau⁻¹
  let w := PowerSeries.map goldenEmbPlus plusJet
  have hκ := Real.log_pos Real.one_lt_goldenRatio
  have hq : ‖q‖ = Real.exp (-2*Real.log φ) := by
    dsimp only [q]
    rw [Real.norm_eq_abs, map_inv₀, abs_inv, minus_scale_large,
      show -2*Real.log φ = -(2*Real.log φ) by ring, Real.exp_neg, jetExp_two_logPhi]
  have hbX : X ∣ reverseT.b := by
    exact (by simpa only [pow_one] using pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 6) :
      X ∣ X^6).trans reverse_b
  have hcX : X ∣ reverseT.c := by
    exact (by simpa only [pow_one] using pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 7) :
      X ∣ X^7).trans reverse_c
  have hb0 : b.coeff 0 = 0 := by
    have h := X_pow_dvd_iff.mp (by simpa only [pow_one] using hbX) 0 (by decide : 0 < 1)
    dsimp only [b]
    rw [coeff_map,h,map_zero]
  have hd0 : d.coeff 0 ≠ 0 := by
    dsimp only [d]
    rw [coeff_map]
    exact (_root_.map_ne_zero goldenEmbPlus).mpr reverse_d
  have href {p : GoldenField[X]} (hp : p.natDegree ≤ 578) :
      ((p.reflect 578).map goldenEmbPlus).natDegree ≤ 578 :=
    natDegree_map_le.trans (natDegree_reflect_le.trans (max_le le_rfl hp))
  have hw : (c : ℝ⟦X⟧)+(d : ℝ⟦X⟧)*w =
      ((a : ℝ⟦X⟧)+(b : ℝ⟦X⟧)*w)*PowerSeries.rescale q w := by
    have hh := sub_eq_zero.mp (transferSlope_formal jetTau⁻¹ jetTau_inv_pow_ne_one (by decide : 0 < 389)
      hcX hbX det_reverse_trailing reverse_d)
    simpa only [map_add,map_mul,jet_map_polynomial,← PowerSeries.rescale_map,a,b,c,d,q,w,plusJet] using
      congrArg (PowerSeries.map goldenEmbPlus) hh
  have haX : X ∣ reverseT.a :=
    (by simpa only [pow_one] using pow_dvd_pow (X : GoldenField[X]) (by decide : 1 ≤ 13) :
      X ∣ X^13).trans reverse_a
  have ha0 : a.coeff 0 = 0 := by
    have h := X_pow_dvd_iff.mp (by simpa only [pow_one] using haX) 0 (by decide : 0 < 1)
    dsimp only [a]
    rw [coeff_map,h,map_zero]
  have hc0 : c.coeff 0 = 0 := by
    have h := X_pow_dvd_iff.mp (by simpa only [pow_one] using hcX) 0 (by decide : 0 < 1)
    dsimp only [c]
    rw [coeff_map,h,map_zero]
  let s := (d.coeff 0)⁻¹
  let p (v : ℝ[X]) := Polynomial.C s*v
  have hp (v : ℝ[X]) (i : ℕ) : (p v).coeff i = s*v.coeff i := coeff_C_mul ..
  have hpdeg {v : ℝ[X]} (hv : v.natDegree ≤ 578) : (p v).natDegree ≤ 578 :=
    (natDegree_C_mul_le _ _).trans hv
  have hs : (p d).coeff 0 = 1 := by rw [hp]; exact inv_mul_cancel₀ hd0
  have ha' : (p a).coeff 0 = 0 := by rw [hp,ha0,mul_zero]
  have hb' : (p b).coeff 0 = 0 := by rw [hp,hb0,mul_zero]
  have hc' : (p c).coeff 0 = 0 := by rw [hp,hc0,mul_zero]
  have hq' : ∀ n : ℕ, 0 < n → q^n ≠ 1 := by
    intro n hn h
    exact jetTau_inv_pow_ne_one n hn ((goldenEmbPlus.injective) (by simpa only [q,map_pow,map_one] using h))
  have hw' : (p c : ℝ⟦X⟧)+(p d : ℝ⟦X⟧)*w =
      ((p a : ℝ⟦X⟧)+(p b : ℝ⟦X⟧)*w)*PowerSeries.rescale q w := by
    simp only [p,Polynomial.coe_mul]
    linear_combination ((Polynomial.C s : ℝ[X]) : ℝ⟦X⟧)*hw
  obtain ⟨A,hA,hG⟩ := overlap_gaussian_bound q (p a) (p b) (p c) (p d) 578 (Real.log φ) hκ hq
    (by decide) (hpdeg (href (degree_a.trans (by decide)))) (hpdeg (href (degree_b.trans (by decide))))
    (hpdeg (href (degree_c.trans (by decide)))) (hpdeg (href degree_d))
  refine ⟨A,overlapDen q (p a) (p b) (p c) (p d),overlapNum q (p a) (p b) (p c) (p d),hA,
    overlapDen_const ..,overlap_lift_projective q _ _ _ _ w hq' ha' hb' hc' hs hw',?_⟩
  intro n
  simpa only [overlapDen,overlapNum,PowerSeries.coeff_mk,Nat.cast_ofNat] using hG n

end FibFrame.Packed
