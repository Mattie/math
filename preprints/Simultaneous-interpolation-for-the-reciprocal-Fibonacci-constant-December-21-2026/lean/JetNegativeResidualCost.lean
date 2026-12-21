module

public import JetNegativeUniform
public import JetNegativeTrunc

@[expose] public section

open Finset Polynomial
open scoped PowerSeries goldenRatio

namespace FibFrame.Gates

open Thin Packed

theorem divergent_right_residual_cost :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 100, ∀ i ∈ band n false, ∀ j < negCap n (radialFloor i),
      let s := radial i
      let t := negCap n (radialFloor i)
      ‖divergentResidual i true j‖ ≤ Real.exp (C*n+jetPhiLog*
        (289*s^2/4+((t:ℝ)-j)^2/389-(radialFloor i:ℝ)*t)) := by
  obtain ⟨B,C,hB,hC,hgate⟩ := divergent_gate_uniform
  obtain ⟨R₀,hR₀,hw₀⟩ := minusJet_other_quadratic
  let R := max 1 R₀
  have hR : 1 ≤ R := le_max_left ..
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hR₀R : R₀ ≤ R := le_max_right ..
  have hκ := jetPhiLog_pos
  have hw (l : ℕ) : ‖PowerSeries.coeff l (PowerSeries.map plusComplex minusJet)‖ ≤
      R^l*jetQuadraticWeight (Real.exp jetPhiLog) 389 l := by
    have h : ‖PowerSeries.coeff l (PowerSeries.map plusComplex minusJet)‖ ≤
        R₀^l*jetQuadraticWeight φ 389 l := by
      simpa only [PowerSeries.coeff_map,jetComplex_norm] using hw₀ l
    rw [jetPhiLog,jetExp_logPhi]
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR₀.le hR₀R _) (by
      unfold jetQuadraticWeight; positivity))
  let K := 200+200*Real.log R+jetPhiLog/389
  let C' := B+C+1+K
  have hlog := Real.log_nonneg hR
  have hK : 0 ≤ K := by positivity
  have hC' : 0 ≤ C' := by positivity
  refine ⟨C',hC',?_⟩
  intro n hn i hi j hj s t
  let x := coordPoint i
  let u := divergentGate i
  let w := PowerSeries.map plusComplex minusJet
  let k := t-j
  let v := radialFloor i
  have hpos := (mem_filter.mp hi).2
  have hx : ‖x‖ = Real.exp (-jetPhiLog*s) := negative_coord_norm i hpos
  have hs0 : 0 ≤ s := (radial_pos i).le
  have hsn : s ≤ (n:ℝ) := radial_le_n i
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast ((by decide : 1 ≤ 100).trans hn)
  have hv : (v:ℝ) ≤ s := (radialFloor_mem i).1
  have hL : max k (jetCut 389 s 0) ≤ 200*n := by
    refine max_le ((Nat.sub_le t j).trans ((negCap_linear_bound hn i hi).trans
      (Nat.mul_le_mul_right n (by decide : 120 ≤ 200)))) ?_
    have hcut := (jetCut_bounds 389 (s := s) (i := 0) (by simpa using hs0)).2
    simp only [Nat.cast_zero,mul_zero,sub_zero] at hcut
    exact_mod_cast (show (jetCut 389 s 0:ℝ) ≤ 200*(n:ℝ) by linarith)
  have hdiff := jet_trunc_difference_eval w (by decide : 0 < 389) hs0 hκ.le hR hx.le hL hw
  let F := (k:ℝ)^2/389-s*k
  have hF : -389*s^2/4 ≤ F := by
    dsimp [F]
    nlinarith only [sq_nonneg ((k:ℝ)-389*s/2)]
  have hpw : (200*(n:ℝ)+1)*R^(200*n) * Real.exp (jetPhiLog/389) ≤ Real.exp (K*n) := by
    have hpoly : 200*(n:ℝ)+1 ≤ Real.exp (200*n) := by
      exact Real.add_one_le_exp _
    have hpow : R^(200*n) = Real.exp (200*Real.log R*n) := by
      calc
        _ = (Real.exp (Real.log R))^(200*n) := by rw [Real.exp_log hR0]
        _ = _ := by rw [← Real.exp_natCast_mul,Nat.cast_mul]; congr 1; push_cast; ring
    rw [hpow]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [K]
    nlinarith only [mul_le_mul_of_nonneg_left hn1 (show 0 ≤ jetPhiLog/389 by positivity)]
  have hdiff' : ‖negativeJetTrunc s x-(w.trunc k).eval x‖ ≤
      Real.exp (K*n)*Real.exp (jetPhiLog*F) := by
    refine hdiff.trans ?_
    dsimp only [F]
    push_cast
    rw [mul_add, Real.exp_add]
    have he : jetPhiLog*(1/389) = jetPhiLog/389 := by ring
    rw [he]
    calc
      _ = ((200*(n:ℝ)+1)*R^(200*n)*Real.exp (jetPhiLog/389))*Real.exp (jetPhiLog*F) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpw (Real.exp_pos _).le
  have hG := hgate n i hi
  let A := 289*jetPhiLog*s^2/4+C*s
  have hu₁ : ‖u.1‖ ≤ B*Real.exp A := hG.1
  have hu₂ : ‖u.2-negativeJetTrunc s x*u.1‖ ≤ B*Real.exp (A+jetPhiLog*F) := by
    refine hG.2.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)
    dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_left hF hκ.le]
  have hrow : ‖u.2-u.1*(w.trunc k).eval x‖ ≤
      B*Real.exp (A+jetPhiLog*F)+
        B*Real.exp A*(Real.exp (K*n)*Real.exp (jetPhiLog*F)) := by
    rw [show u.2-u.1*(w.trunc k).eval x =
      (u.2-negativeJetTrunc s x*u.1)+u.1*(negativeJetTrunc s x-(w.trunc k).eval x) by ring]
    refine (norm_add_le ..).trans (add_le_add hu₂ ?_)
    rw [norm_mul]
    exact mul_le_mul hu₁ hdiff' (norm_nonneg _) (by positivity)
  have hrow' : ‖u.2-u.1*(w.trunc k).eval x‖ ≤ Real.exp (C'*n+289*jetPhiLog*s^2/4+jetPhiLog*F) := by
    have hbase : B*Real.exp (A+jetPhiLog*F) ≤ Real.exp (B+A+jetPhiLog*F) := by
      rw [show B+A+jetPhiLog*F = B+(A+jetPhiLog*F) by ring, Real.exp_add B (A+jetPhiLog*F)]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp B] : B ≤ Real.exp B) (Real.exp_pos _).le
    have h₂ : B*Real.exp A*(Real.exp (K*n)*Real.exp (jetPhiLog*F)) ≤
        Real.exp (B+A+jetPhiLog*F)*Real.exp (K*n) := by
      calc
        _ = (B*(Real.exp A*Real.exp (jetPhiLog*F)))*Real.exp (K*n) := by ring
        _ = (B*Real.exp (A+jetPhiLog*F))*Real.exp (K*n) := by rw [← Real.exp_add]
        _ ≤ _ := mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le
    refine hrow.trans ((add_le_add hbase h₂).trans ?_)
    have hE : 1 ≤ Real.exp (K*n) := Real.one_le_exp (by positivity)
    calc
      _ ≤ 2*Real.exp (B+A+jetPhiLog*F)*Real.exp (K*n) := by
        have hmul := le_mul_of_one_le_right (Real.exp_pos (B+A+jetPhiLog*F)).le hE
        linarith
      _ ≤ Real.exp 1*Real.exp (B+A+jetPhiLog*F)*Real.exp (K*n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [C',A]
        nlinarith only [mul_le_mul_of_nonneg_left hsn hC,
          mul_le_mul_of_nonneg_left hn1 (show 0 ≤ B+1 by positivity)]
  rw [divergentResidual_right, norm_mul, norm_pow, show ‖coordPoint i‖ = _ from hx,
    ← Real.exp_natCast_mul]
  refine (mul_le_mul_of_nonneg_left hrow' (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hkj : (k:ℝ)+(j:ℝ) = t := by exact_mod_cast (Nat.sub_add_cancel hj.le)
  have hexp : -jetPhiLog*s*(j:ℝ)+(C'*(n:ℝ)+289*jetPhiLog*s^2/4+jetPhiLog*F) =
      C'*n+jetPhiLog*(289*s^2/4+((t:ℝ)-j)^2/389-s*t) := by
    have hk : (k:ℝ) = (t:ℝ)-j := by linarith
    dsimp only [F]
    rw [hk]
    ring
  rw [mul_comm (j:ℝ), hexp]
  have ht := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg t)
  nlinarith only [mul_le_mul_of_nonneg_left ht hκ.le]

end FibFrame.Gates
