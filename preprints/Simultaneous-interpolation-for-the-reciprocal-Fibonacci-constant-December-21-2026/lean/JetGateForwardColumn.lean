module

public import JetGateForwardEval
public import JetGateReverseColumn
public import JetForwardUniform

@[expose] public section

open Polynomial
open scoped PowerSeries goldenRatio

namespace FibFrame.Gates

open Packed Thin FibonacciMass

noncomputable def positiveJetValue (y : ℂ) : ℂ :=
  jetEval (PowerSeries.map plusComplex plusJet) y

noncomputable def positiveJetTrunc (s : ℝ) (y : ℂ) : ℂ :=
  ((PowerSeries.map plusComplex forwardJet).trunc (jetCut 389 s 0)).eval y

private theorem positive_change :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ s ≥ S, ∀ y : ℂ,
      ‖y‖ ≤ Real.exp (-jetPhiLog*s) →
      ‖positiveJetValue y‖ ≤ 1 ∧
      (1/2:ℝ) ≤ ‖1-positiveJetValue y*positiveJetTrunc0 s y‖ ∧
      ‖positiveJetTrunc s y*(1-positiveJetValue y*positiveJetTrunc0 s y)-positiveJetTrunc0 s y‖ ≤
        B*Real.exp (-(jetPhiLog*389)*s^2/4+C*s) := by
  obtain ⟨R₁,hR₁,hw⟩ := plusJet_geometric
  obtain ⟨R₂,hR₂,hz₀⟩ := forwardJet0_quadratic
  obtain ⟨R₃,hR₃,hz⟩ := forwardJet_quadratic
  let R := max R₁ (max R₂ R₃)
  have hr₁ : R₁ ≤ R := le_max_left ..
  have hr₂ : R₂ ≤ R := (le_max_left ..).trans (le_max_right ..)
  have hr₃ : R₃ ≤ R := (le_max_right ..).trans (le_max_right ..)
  have hR : 0 ≤ R := hR₁.le.trans hr₁
  let w := PowerSeries.map plusComplex plusJet
  let z₀ := PowerSeries.map plusComplex forwardJet0
  let z := PowerSeries.map plusComplex forwardJet
  have hw' (i : ℕ) : ‖PowerSeries.coeff i w‖ ≤ R^i := by
    dsimp only [w]
    rw [PowerSeries.coeff_map, jetComplex_norm]
    exact (by simpa only [PowerSeries.coeff_map] using hw i : |goldenEmbPlus (PowerSeries.coeff i plusJet)| ≤ R₁^i).trans
      (pow_le_pow_left₀ hR₁.le hr₁ i)
  have hw0 : PowerSeries.constantCoeff w = 0 := by
    dsimp only [w]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, plusJet, transferSlope_const, map_zero]
  have hz₀' (i : ℕ) : ‖PowerSeries.coeff i z₀‖ ≤ R^i*jetQuadraticWeight (Real.exp jetPhiLog) 389 i := by
    dsimp only [z₀]
    rw [PowerSeries.coeff_map, jetComplex_norm, jetPhiLog, jetExp_logPhi]
    refine (by simpa only [PowerSeries.coeff_map] using hz₀ i :
      |goldenEmbPlus (PowerSeries.coeff i forwardJet0)| ≤ R₂^i*jetQuadraticWeight φ 389 i).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR₂.le hr₂ i) (by unfold jetQuadraticWeight; positivity)
  have hz' (i : ℕ) : ‖PowerSeries.coeff i z‖ ≤ R^i*jetQuadraticWeight (Real.exp jetPhiLog) 389 i := by
    dsimp only [z]
    rw [PowerSeries.coeff_map, jetComplex_norm, jetPhiLog, jetExp_logPhi]
    refine (by simpa only [PowerSeries.coeff_map] using hz i :
      |goldenEmbPlus (PowerSeries.coeff i forwardJet)| ≤ R₃^i*jetQuadraticWeight φ 389 i).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR₃.le hr₃ i) (by unfold jetQuadraticWeight; positivity)
  have hf : forwardJet*(1-plusJet*forwardJet0) = forwardJet0 := by
    rw [forwardJet, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
    simp only [map_sub, map_one, map_mul, plusJet, transferSlope_const, zero_mul, sub_zero]
    exact one_ne_zero
  have h : z*(1-w*z₀) = z₀ := by
    simpa only [map_sub, map_one, map_mul, z, w, z₀] using congrArg (PowerSeries.map plusComplex) hf
  exact forward_change_uniform w z₀ z hR jetPhiLog_pos (by decide) hw' hw0 hz₀' hz' h

theorem forward_circle_columns :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (m : Mode) (r : ℕ), m.positive = true →
      let s := (r : ℝ)/m.slope
      S ≤ s → ∀ y : ℂ, ‖y‖ = Real.exp (-jetPhiLog*s) →
      let u := jetGateColumn plusOrderComplex true y⁻¹ (height m r) (pick m r)
      let u' := u.2-positiveJetValue y*u.1
      let A := B*Real.exp (289*jetPhiLog*s^2/4+C*s)
      ‖u'‖ ≤ A ∧ ‖u.1‖ ≤ A ∧
        ‖u.1-u'*positiveJetTrunc s y‖ ≤ B*Real.exp ((289-389)*jetPhiLog*s^2/4+C*s) := by
  obtain ⟨S₁,B₁,C₁,hS₁,hB₁,hC₁,h⟩ := forward_circle_rows
  obtain ⟨S₂,B₂,C₂,hS₂,hB₂,hC₂,hchange⟩ := positive_change
  let S := max S₁ S₂
  let B := 34*B₁*(1+2*B₂)
  let C := C₁+C₂
  refine ⟨S,B,C,hS₁.trans (le_max_left ..),by positivity,by positivity,?_⟩
  intro m r _ s hs y hy
  have hh := gate_height_log_radii m r
  have hs0 : 0 ≤ s := by linarith only [hS₁, le_max_left S₁ S₂, hs]
  obtain ⟨hr,hall⟩ := h s ((le_max_left ..).trans hs) y hy (height m r) hh.1 hh.2
  obtain ⟨hW,hden,hres⟩ := hchange s ((le_max_right ..).trans hs) y hy.le
  let M := (U true (height m r)).map (eval₂RingHom plusOrderComplex y⁻¹)
  let g := gateScale plusOrderComplex true y⁻¹ (height m r)
  let j := pick m r
  let u := g • chooseColumn M j
  let u' := u.2-positiveJetValue y*u.1
  let A₁ := B₁*Real.exp (289*jetPhiLog*s^2/4+C₁*s)
  have hu := normalized_gate_column_entries M g j (pick_le m r) hall
  have hv := (normalized_gate_column_bound M g (1,-positiveJetTrunc0 s y) j (pick_le m r)).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num))
  have hv' : ‖u.1-positiveJetTrunc0 s y*u.2‖ ≤
      (17*B₁)*Real.exp ((289-389)*jetPhiLog*s^2/4+C₁*s) := by
    simpa only [gateDot, neg_mul, one_mul, ← sub_eq_add_neg, mul_assoc, u] using hv
  have hentry : ‖u'‖ ≤ 34*A₁ := by
    change ‖u.2-positiveJetValue y*u.1‖ ≤ _
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul]
    have hmul := mul_le_mul hW hu.1 (norm_nonneg _) zero_le_one
    have hU : ‖u.2‖ ≤ 17*A₁ := hu.2
    simp only [one_mul] at hmul
    linarith only [hU, hmul]
  have hrest := jet_forward_changed_bound (U := 34*A₁) (by norm_num : (0:ℝ) < 1/2) hden hv'
    (by rw [← norm_neg (positiveJetValue y*u.1-u.2), neg_sub]; exact hentry) hres
  have hentry' : 34*A₁ ≤ B*Real.exp (289*jetPhiLog*s^2/4+C*s) := by
    dsimp [A₁, B, C]
    rw [← mul_assoc (34:ℝ) B₁]
    apply mul_le_mul
    · apply le_mul_of_one_le_right (by positivity)
      linarith
    · exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hC₂ hs0])
    · positivity
    · positivity
  have hsmall : ‖u.1-u'*positiveJetTrunc s y‖ ≤
      B*Real.exp ((289-389)*jetPhiLog*s^2/4+C*s) := by
    refine hrest.trans ?_
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1/2)]
    have he₀ : Real.exp ((289-389)*jetPhiLog*s^2/4+C₁*s) ≤
        Real.exp ((289-389)*jetPhiLog*s^2/4+C*s) := by
      apply Real.exp_le_exp.mpr
      dsimp [C]
      nlinarith only [mul_nonneg hC₂ hs0]
    have he₁ : Real.exp (289*jetPhiLog*s^2/4+C₁*s)*
        Real.exp (-(jetPhiLog*389)*s^2/4+C₂*s) =
        Real.exp ((289-389)*jetPhiLog*s^2/4+C*s) := by rw [← Real.exp_add]; congr 1; dsimp [C]; ring
    calc
      _ ≤ 17*B₁*Real.exp ((289-389)*jetPhiLog*s^2/4+C*s)+
          34*A₁*(B₂*Real.exp (-(jetPhiLog*389)*s^2/4+C₂*s)) :=
        add_le_add (mul_le_mul_of_nonneg_left he₀ (by positivity)) le_rfl
      _ = _ := by
        dsimp [A₁,B]
        rw [show 34*(B₁*Real.exp (289*jetPhiLog*s^2/4+C₁*s))*
            (B₂*Real.exp (-(jetPhiLog*389)*s^2/4+C₂*s)) =
            34*B₁*B₂*(Real.exp (289*jetPhiLog*s^2/4+C₁*s)*
              Real.exp (-(jetPhiLog*389)*s^2/4+C₂*s)) by ring, he₁]
        ring
  exact ⟨hentry.trans hentry', hu.1.trans (by
    change 17*A₁ ≤ _
    exact (by linarith only [mul_nonneg hB₁ (Real.exp_pos (289*jetPhiLog*s^2/4+C₁*s)).le] :
      17*A₁ ≤ 34*A₁).trans hentry'), hsmall⟩

end FibFrame.Gates
