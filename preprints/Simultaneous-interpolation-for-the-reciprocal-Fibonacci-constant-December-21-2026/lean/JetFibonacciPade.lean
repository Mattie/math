module

public import JetPade
public import JetFibonacciPrefix

@[expose] public section

open Polynomial
open scoped PowerSeries goldenRatio

namespace FibFrame.Packed

open Thin

theorem plusJet_pade :
    ∃ C ≥ 0, ∀ n : ℕ, ∃ Q : ℝ[X], Q.coeff 0 = 1 ∧ Q.natDegree ≤ 578*n ∧
      (∀ i, |Q.coeff i| ≤ Real.exp (C*((n:ℝ)+1))) ∧
      (∀ i > 578*n,
        |PowerSeries.coeff i ((Q : ℝ⟦X⟧)*PowerSeries.map goldenEmbPlus plusJet)| ≤
          Real.exp (C*((i:ℝ)+n+1)-389*Real.log φ*(n:ℝ)*((n:ℝ)-1))) := by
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
  have hq' : ‖q‖ ≤ 1 := plus_scale_small.le
  have hdet : X^389 ∣ a*d-b*c := by
    obtain ⟨v,hv⟩ := det_reverse_trailing
    refine ⟨v.map goldenEmbPlus, ?_⟩
    simpa only [a,b,c,d,Block.det,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X] using congrArg (fun p : GoldenField[X] => p.map goldenEmbPlus) hv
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
  obtain ⟨B,hB,R,hR,h⟩ := jet_pade_estimates q a b c d w 389 578 hq' hdet hb0 hd0
    (href (degree_a.trans (by decide))) (href (degree_b.trans (by decide)))
    (href (degree_c.trans (by decide))) (href degree_d) hw
    (by simpa only [Real.norm_eq_abs,w] using plusJet_geometric)
  let H := max B R
  have hBH : B ≤ H := le_max_left ..
  have hRH : R ≤ H := le_max_right ..
  have hH : 1 ≤ H := hB.trans hBH
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  let C := 579*Real.log H
  have hlog : 0 ≤ Real.log H := Real.log_nonneg hH
  have hC : 0 ≤ C := by positivity
  refine ⟨C,hC,fun n => ?_⟩
  obtain ⟨Q,hQ0,hQdeg,hQ,herr⟩ := h n
  have hbound (i : ℕ) : B^n*R^i ≤ Real.exp (Real.log H*((n:ℝ)+i)) := by
    refine (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hB) hBH n)
      (pow_le_pow_left₀ (zero_le_one.trans hR) hRH i) (pow_nonneg (zero_le_one.trans hR) _) (by positivity)).trans_eq ?_
    rw [← pow_add]
    calc
      H^(n+i) = (Real.exp (Real.log H))^(n+i) := by rw [Real.exp_log hH0]
      _ = _ := by rw [← Real.exp_natCast_mul, Nat.cast_add, mul_comm]
  refine ⟨Q,hQ0,hQdeg,fun i => ?_,fun i hi => ?_⟩
  · by_cases hi : i ≤ 578*n
    · refine ((hQ i).trans (hbound i)).trans (Real.exp_le_exp.mpr ?_)
      have hi' : (i:ℝ) ≤ 578*(n:ℝ) := by exact_mod_cast hi
      have := mul_le_mul_of_nonneg_left hi' hlog
      dsimp [C]
      nlinarith only [this,hlog]
    · rw [coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt (Nat.lt_of_not_ge hi)), abs_zero]
      positivity
  · have ht : 2*(jetTri n:ℝ) = (n:ℝ)*((n:ℝ)-1) := by
      cases n with
      | zero => simp [jetTri]
      | succ n =>
        have h := jetTri_twice (n+1)
        simp only [Nat.add_sub_cancel] at h
        have hc := congrArg (fun m : ℕ => (m:ℝ)) h
        push_cast at hc ⊢
        nlinarith only [hc]
    have hquad : ‖q‖^(389*jetTri n) = Real.exp (-389*Real.log φ*(n:ℝ)*((n:ℝ)-1)) := by
      rw [hq, ← Real.exp_natCast_mul, Nat.cast_mul]
      congr 1
      norm_num
      nlinarith only [congrArg (fun t : ℝ => Real.log φ*t) ht]
    refine (herr i hi).trans ((mul_le_mul_of_nonneg_right (hbound i) (by positivity)).trans ?_)
    rw [hquad, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [C]
    have hz := mul_nonneg hlog (show 0 ≤ (n:ℝ)+(i:ℝ) by positivity)
    nlinarith only [hlog,hz]

end FibFrame.Packed
