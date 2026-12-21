module

public import JetGateEval

@[expose] public section

open Polynomial
open scoped BigOperators goldenRatio

namespace FibFrame.Gates

open Packed Thin

theorem forward_circle_rows :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ s ≥ S, ∀ y : ℂ, ‖y‖ = Real.exp (-jetPhiLog*s) →
      ∀ h : ℕ, s/2 ≤ (h : ℝ) → (h : ℝ) ≤ s/2+3 →
      let M := (U true h).map (eval₂RingHom plusOrderComplex y⁻¹)
      let g := gateScale plusOrderComplex true y⁻¹ h
      (‖g • gateRow M (1,-positiveJetTrunc0 s y)‖ ≤
        B*Real.exp ((289-389)*jetPhiLog*s^2/4+C*s)) ∧
      (∀ v : ℂ × ℂ, ‖g • gateRow M v‖ ≤
        B*Real.exp (289*jetPhiLog*s^2/4+C*s)*‖v‖) := by
  obtain ⟨S,B,C,hS,hB,hC,h⟩ := forwardJet_prefix
  have hκ := jetPhiLog_pos
  let q := plusComplex jetTau
  let T₀ (y : ℂ) := gateRow (reverseT.map (eval₂RingHom plusComplex (q*y)))
  let u (y : ℂ) (s : ℝ) : ℂ × ℂ := (1,-positiveJetTrunc0 s y)
  let R := Real.exp (8*jetPhiLog)
  obtain ⟨M,hM,hT'⟩ := eval₂_block_uniform plusComplex reverseT (Real.exp_pos (8*jetPhiLog)).le
  have hq : ‖q‖ = Real.exp (2*jetPhiLog) := plusComplex_tau_norm
  have hT (z : ℂ) (hz : ‖z‖ ≤ Real.exp (6*jetPhiLog)) (v : ℂ × ℂ) :
      ‖T₀ z v‖ ≤ M*‖v‖ := by
    apply hT'
    rw [norm_mul,hq,show 8*jetPhiLog = 2*jetPhiLog+6*jetPhiLog by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
  have hPre (s : ℝ) (hs : S ≤ s) (y : ℂ) (hy : ‖y‖ = Real.exp (-jetPhiLog*s)) :
      ‖jetIterate (fun i => T₀ (jetPoint q y i)) 0 (jetStop s S) (u y s)‖ ≤
        B*Real.exp (-(jetPhiLog*389)*s^2/4+C*s) := by
    simpa only [jetPhiLog, T₀, u, q, positiveJetTrunc0, jetAt_initial, gateRow,
      jetDirection, Bool.false_eq_true, ite_false, Block.map, coe_eval₂RingHom, ← jetPoint_succ] using h s hs y hy.le
  obtain ⟨B',C',hB',hC',hfull⟩ := jet_full_laurent_bound T₀ u q 289 hκ.le
    (by positivity : 0 ≤ jetPhiLog*389) hS hB hC hM hq hT hPre
  let B₀ := M^3*Real.exp (3*(289*jetPhiLog))
  let C₀ := (Real.log M+289*jetPhiLog)/2
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; exact div_nonneg (add_nonneg (Real.log_nonneg hM) (by positivity)) (by norm_num)
  refine ⟨S,max B' B₀,max C' C₀,hS,hB'.trans (le_max_left ..),hC'.trans (le_max_left ..),
    fun s hs y hy n hn hn' => ?_⟩
  have hs0 : 0 ≤ s := by linarith
  have hq0 : q ≠ 0 := norm_pos_iff.mp (by rw [hq]; positivity)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; positivity)
  have hq1 : ‖q⁻¹^289‖ ≤ 1 := by
    rw [norm_pow,norm_inv,hq]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity)))
  have hite (v : ℂ × ℂ) :
      gateScale plusOrderComplex true y⁻¹ n • gateRow ((U true n).map
        (eval₂RingHom plusOrderComplex y⁻¹)) v =
      (q⁻¹^289)^n •
        jetIterate (fun i => (jetPoint q y i)⁻¹^289 • T₀ (jetPoint q y i)) 0 n v := by
    have hh := forward_gate_laurent plusComplex y⁻¹ n v (inv_ne_zero hy0)
      (by rw [plusOrderComplex_t]; exact hq0)
    have hz (i : ℕ) : jetPoint q⁻¹ y⁻¹ (i+1) = (jetPoint q y (i+1))⁻¹ := by
      simp only [jetPoint, mul_inv_rev, inv_pow]
      exact mul_comm _ _
    have hh' : gateScale plusOrderComplex true y⁻¹ n • gateRow ((U true n).map
        (eval₂RingHom plusOrderComplex y⁻¹)) v =
      jetIterate (fun i => (jetPoint q⁻¹ y⁻¹ (i+1))^289 • gateRow
        (reverseT.map (eval₂RingHom plusComplex (jetPoint q⁻¹ y⁻¹ (i+1))⁻¹))) 0 n v := by
      simpa only [gateScale, ite_true, plusOrderComplex_t, q] using hh
    rw [hh']
    have he := jetIterate_scaled
      (fun i => (jetPoint q y i)⁻¹^289 • T₀ (jetPoint q y i)) (fun _ => q⁻¹^289) 0 n v
    rw [Finset.prod_const, Finset.card_range] at he
    rw [← he]
    apply congrArg (fun L : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) => L v)
    apply jetIterate_congr_steps
    intro i _ _
    rw [hz, inv_inv, jetPoint_succ, mul_inv_rev, mul_pow, smul_smul, mul_comm (q⁻¹^289)]
  have hremove (v : ℂ × ℂ) :
      ‖gateScale plusOrderComplex true y⁻¹ n • gateRow ((U true n).map
        (eval₂RingHom plusOrderComplex y⁻¹)) v‖ ≤
      ‖jetIterate (fun i => (jetPoint q y i)⁻¹^289 • T₀ (jetPoint q y i)) 0 n v‖ := by
    rw [hite, norm_smul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq1)
  obtain ⟨h1,h2⟩ := hfull s hs y hy n hn hn'
  constructor
  · refine (hremove _).trans (h1.trans ?_)
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (hB'.trans (le_max_left ..))
    have hLin := mul_le_mul_of_nonneg_right (le_max_left C' C₀) hs0
    norm_num only [Nat.cast_ofNat]
    rw [show (289:ℝ)*jetPhiLog-jetPhiLog*389 = (289-389)*jetPhiLog by ring]
    linarith
  · intro v
    refine (hremove _).trans ((h2 v).trans ?_)
    change B₀*Real.exp (289*jetPhiLog*s^2/4+C₀*s)*‖v‖ ≤ _
    gcongr
    · exact le_max_right _ _
    · exact le_max_right _ _

end FibFrame.Gates
