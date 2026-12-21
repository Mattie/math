module

public import JetFibonacciPrefix
public import JetFullProduct
public import JetGateColumn

@[expose] public section

open Polynomial
open scoped PowerSeries BigOperators goldenRatio

namespace FibFrame.Gates

open Packed Thin FibonacciMass

noncomputable abbrev plusComplex : GoldenField →+* ℂ := jetComplex goldenEmbPlus
noncomputable abbrev plusOrderComplex : O →+* ℂ := plusComplex.comp goldenOrderIncl

noncomputable def jetPhiLog : ℝ := Real.log φ

theorem jetPhiLog_pos : 0 < jetPhiLog := Real.log_pos Real.one_lt_goldenRatio

theorem plusComplex_tau_norm : ‖plusComplex jetTau‖ = Real.exp (2*jetPhiLog) := by
  rw [jetComplex_norm, minus_scale_large, jetPhiLog, jetExp_two_logPhi]

theorem plusOrderComplex_t : plusOrderComplex t = plusComplex jetTau := by
  change plusComplex (goldenOrderIncl t) = plusComplex jetTau
  rw [incl_t]
  rfl

theorem eval₂_block_uniform {K : Type*} [NormedField K] (f : GoldenField →+* K)
    (M : Block GoldenField[X]) {R : ℝ} (_hR : 0 ≤ R) :
    ∃ A ≥ 1, ∀ x : K, ‖x‖ ≤ R → ∀ v,
      ‖gateRow (M.map (eval₂RingHom f x)) v‖ ≤ A*‖v‖ := by
  let S (p : GoldenField[X]) := ∑ i ∈ Finset.range (p.map f).natDegree.succ, ‖(p.map f).coeff i‖*R^i
  have hEval (p : GoldenField[X]) (x : K) (hx : ‖x‖ ≤ R) : ‖p.eval₂ f x‖ ≤ S p := by
    rw [← Polynomial.eval_map]
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx i) (norm_nonneg _)
  let P := max (max (S M.a) (S M.b)) (max (S M.c) (S M.d))
  refine ⟨max 1 (2*P), le_max_left .., fun x hx v => ?_⟩
  have ha := (hEval M.a x hx).trans (show S M.a ≤ P from (le_max_left ..).trans (le_max_left ..))
  have hb := (hEval M.b x hx).trans (show S M.b ≤ P from (le_max_right ..).trans (le_max_left ..))
  have hc := (hEval M.c x hx).trans (show S M.c ≤ P from (le_max_left ..).trans (le_max_right ..))
  have hd := (hEval M.d x hx).trans (show S M.d ≤ P from (le_max_right ..).trans (le_max_right ..))
  exact (jetMatrixAction_norm _ _ _ _ P ha hb hc hd v).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 (2*P)) (norm_nonneg _))

theorem jetAt_initial {K : Type*} [NormedField K] (w : K⟦X⟧) (D : ℕ) (s : ℝ) (q x : K) :
    jetAt w D s q x 0 = (w.trunc (jetCut D s 0)).eval x := by
  simp [jetAt, jetPoint]

noncomputable def negativeJetTrunc (s : ℝ) (x : ℂ) : ℂ :=
  ((PowerSeries.map plusComplex minusJet).trunc (jetCut 389 s 0)).eval x

noncomputable def positiveJetTrunc0 (s : ℝ) (y : ℂ) : ℂ :=
  ((PowerSeries.map plusComplex forwardJet0).trunc (jetCut 389 s 0)).eval y

theorem reverse_circle_rows :
    ∃ S B C : ℝ, 2 ≤ S ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ s ≥ S, ∀ x : ℂ, ‖x‖ = Real.exp (-jetPhiLog*s) →
      ∀ h : ℕ, s/2 ≤ (h : ℝ) → (h : ℝ) ≤ s/2+3 →
      let M := (U false h).map (eval₂RingHom plusOrderComplex x)
      let g := gateScale plusOrderComplex false x h
      (‖g • gateRow M (-negativeJetTrunc s x,1)‖ ≤
        B*Real.exp ((289-389)*jetPhiLog*s^2/4+C*s)) ∧
      (∀ v : ℂ × ℂ, ‖g • gateRow M v‖ ≤
        B*Real.exp (289*jetPhiLog*s^2/4+C*s)*‖v‖) := by
  obtain ⟨S,B,C,hS,hB,hC,h⟩ := minusJet_reverse_prefix
  have hκ := jetPhiLog_pos
  let q := plusComplex jetTau
  let T₀ (x : ℂ) := gateRow (T.adj.map (eval₂RingHom plusComplex x))
  let u (x : ℂ) (s : ℝ) : ℂ × ℂ := (-negativeJetTrunc s x,1)
  obtain ⟨M,hM,hT⟩ := eval₂_block_uniform plusComplex T.adj (Real.exp_pos (6*jetPhiLog)).le
  have hPre (s : ℝ) (hs : S ≤ s) (x : ℂ) (hx : ‖x‖ = Real.exp (-jetPhiLog*s)) :
      ‖jetIterate (fun i => T₀ (jetPoint q x i)) 0 (jetStop s S) (u x s)‖ ≤
        B*Real.exp (-(jetPhiLog*389)*s^2/4+C*s) := by
    simpa only [jetPhiLog, T₀, u, q, negativeJetTrunc, jetAt_initial, gateRow,
      jetDirection, jetDirectionalAction, ite_eq_left rfl, ite_true, Block.map, Block.adj, coe_eval₂RingHom, eval₂_neg]
      using h s hs x hx.le
  obtain ⟨B',C',hB',hC',hfull⟩ := jet_full_laurent_bound T₀ u q 289 jetPhiLog_pos.le
    (by positivity : 0 ≤ jetPhiLog*389) hS hB hC hM plusComplex_tau_norm hT hPre
  let B₀ := M^3*Real.exp (3*(289*jetPhiLog))
  let C₀ := (Real.log M+289*jetPhiLog)/2
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; exact div_nonneg (add_nonneg (Real.log_nonneg hM) (by positivity)) (by norm_num)
  refine ⟨S,max B' B₀,max C' C₀,hS,hB'.trans (le_max_left ..),hC'.trans (le_max_left ..),
    fun s hs x hx n hn hn' => ?_⟩
  have hs0 : 0 ≤ s := by linarith
  have hite (v : ℂ × ℂ) :
      gateScale plusOrderComplex false x n • gateRow ((U false n).map
        (eval₂RingHom plusOrderComplex x)) v =
      jetIterate (fun i => (jetPoint q x i)⁻¹^289 • T₀ (jetPoint q x i)) 0 n v := by
    have hh := reverse_gate_laurent plusOrderComplex x n v
    simpa only [gateScale, ite_false, Bool.false_eq_true, plusOrderComplex_t, gate_eval_from_field,
      ← Block.map_adj, T₀, q] using hh
  obtain ⟨h1,h2⟩ := hfull s hs x hx n hn hn'
  constructor
  · rw [hite]
    refine h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (hB'.trans (le_max_left ..)))
    have hLin := mul_le_mul_of_nonneg_right (le_max_left C' C₀) hs0
    norm_num only [Nat.cast_ofNat]
    rw [show (289:ℝ)*jetPhiLog-jetPhiLog*389 = (289-389)*jetPhiLog by ring]
    linarith
  · intro v
    rw [hite]
    refine (h2 v).trans ?_
    change B₀*Real.exp (289*jetPhiLog*s^2/4+C₀*s)*‖v‖ ≤ _
    gcongr
    · exact le_max_right _ _
    · exact le_max_right _ _

end FibFrame.Gates
