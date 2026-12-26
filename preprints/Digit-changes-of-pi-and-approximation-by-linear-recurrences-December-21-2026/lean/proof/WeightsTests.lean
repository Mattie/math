import WeightsBasic
import JetsInterpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter Real PiExchange
open scoped Topology

namespace PiClose

noncomputable section

namespace MixedWeights

variable {m : ℕ} {a d D : ℝ} {x : MixedTuple m a d D}

structure GapAt (W : MixedWeights x) (c : ℝ) : Prop where
  pos : 0 < c
  ratio : ∀ i, 1 < c * (W.u i : ℝ)
  gap : ∀ i j, i < j → c * (W.u i : ℝ) * (W.xCast i : ℝ) < (W.xCast j : ℝ)
  volume : ((m : ℝ)+1) * W.K < c^m * (W.U : ℝ)

structure FullAt (W : MixedWeights x) (w : ℚ) (c : ℝ) : Prop where
  w_pos : 0 < w
  κ_pos : 0 < W.κ
  first : ∀ i, c * (W.κ : ℝ) < (W.xCast i : ℝ)
  volume : ((m : ℝ)+1)^2 * W.K * ((w : ℝ) / W.κ) < c^(m+1) * (W.U : ℝ)

structure WeightScale (m : ℕ) (a d D : ℝ) : Prop where
  m_one : 1 ≤ (m : ℝ)
  smallLog : 3 * log ((m : ℝ)+1) ≤ ((1-a)*d/4) * √(m : ℝ)
  logTwo : 3 * log ((m : ℝ)+1) ≤ (log 2 / 2) * √(m : ℝ)
  logLarge : log 2 + 1 < 3 * log ((m : ℝ)+1)
  rootLarge : 1 ≤ (d/2) * √(m : ℝ)
  rootExp : log 2 ≤ (a*d/2) * √(m : ℝ)
  high : 2 * (D * (m : ℝ) + 1) < (m : ℝ)^2

private theorem eventually_log_le_sqrt {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, 3 * log ((m : ℝ)+1) ≤ η * √(m : ℝ) := by
  have hlo := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def
    (show 0 < η/6 by positivity)
  obtain ⟨A, hA⟩ := eventually_atTop.1 hlo
  obtain ⟨N, hN⟩ := exists_nat_gt (max A 1)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hc : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hmR : (1 : ℝ) ≤ m := (le_max_right _ _).trans (hN.le.trans hc)
  have hlog := hA ((m : ℝ)+1) (by
    have h := (le_max_left A 1).trans (hN.le.trans hc)
    linarith)
  rw [← sqrt_eq_rpow, norm_of_nonneg (sqrt_nonneg _),
    norm_of_nonneg (log_nonneg (by linarith))] at hlog
  have hroots : √((m : ℝ)+1) ≤ 2 * √(m : ℝ) := by
    apply sqrt_le_iff.2
    have := sq_sqrt (show 0 ≤ (m : ℝ) by positivity)
    exact ⟨by positivity, by nlinarith⟩
  linarith [mul_le_mul_of_nonneg_left hroots (show 0 ≤ η/6 by positivity)]

private theorem eventually_weightScale {a d D : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) (hD : 0 < D) :
    ∀ᶠ m : ℕ in atTop, WeightScale m a d D := by
  have hnat : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hroot := tendsto_sqrt_atTop.comp hnat
  have hlog := tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 hnat)
  have htwo : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [hnat.eventually (eventually_gt_atTop (2*D+3)),
    hroot.eventually (eventually_ge_atTop (2/d)),
    hroot.eventually (eventually_ge_atTop (log 2 / (a*d/2))),
    hlog.eventually (eventually_gt_atTop (log 2+1)),
    eventually_log_le_sqrt (show 0 < (1-a)*d/4 by positivity),
    eventually_log_le_sqrt (show 0 < log 2/2 by positivity)] with m hm hr he hl hs ht
  have hmp : (1 : ℝ) ≤ m := by linarith
  change 2/d ≤ √(m : ℝ) at hr
  change log 2 / (a*d/2) ≤ √(m : ℝ) at he
  change log 2+1 < log ((m : ℝ)+1) at hl
  refine ⟨hmp, hs, ht, by linarith, ?_, ?_, ?_⟩
  · linarith [(div_le_iff₀ hd).1 hr]
  · simpa [mul_comm] using (div_le_iff₀ (show 0 < a*d/2 by positivity)).1 he
  · nlinarith [mul_pos (show 0 < (m : ℝ) by positivity)
      (show 0 < (m : ℝ) - (2*D+3) by linarith)]

variable (W : MixedWeights x)

private theorem logOrd_bounds (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d)
    (h : WeightScale m a d D) :
    0 < W.S ∧ 2 ≤ exp (a*W.S) ∧ W.cOrdLog < 0 ∧
      W.cOrdLog ≤ 3 * log ((m : ℝ)+1) / m := by
  have hmp : 0 < (m : ℝ) := by linarith [h.m_one]
  have hm : 0 < m := by exact_mod_cast hmp
  have hsInv : ((m : ℝ)^3)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    exact one_le_pow₀ h.m_one
  have hs : (d/2)*√(m : ℝ) ≤ W.S := by
    linarith [(W.S_bounds hm).1, h.rootLarge]
  have hSp : 0 < W.S := lt_of_lt_of_le (by positivity) hs
  have he : 2 ≤ exp (a*W.S) := by
    rw [← exp_log (show (0 : ℝ) < 2 by norm_num), exp_le_exp]
    have hb := mul_le_mul_of_nonneg_left hs ha.le
    linarith [h.rootExp]
  have hk := W.log_K_le ha.le
  have hstrict : 3 * log ((m : ℝ)+1) + log W.K - W.S < 0 := by
    have hb := mul_le_mul_of_nonneg_left hs (sub_nonneg.2 ha1.le)
    have hγ : 0 < ((1-a)*d/4) * √(m : ℝ) := by positivity
    nlinarith only [hb, hk, h.smallLog, hγ]
  refine ⟨hSp, he, div_neg_of_neg_of_pos hstrict hmp, ?_⟩
  apply div_le_div_of_nonneg_right _ hmp.le
  nlinarith [mul_nonneg (sub_nonneg.2 ha1.le) hSp.le]

private theorem logOrd_ratio (ha : 0 < a) (ha1 : a < 1)
    (h : WeightScale m a d D) (he : 2 ≤ exp (a*W.S)) (i : Fin m) :
    0 < W.cOrdLog + log (W.u i : ℝ) := by
  have hmp : 0 < (m : ℝ) := by linarith [h.m_one]
  have hm : 0 < m := by exact_mod_cast hmp
  have hsq := sq_sqrt hmp.le
  have hsqrt : 0 < √(m : ℝ) := by positivity
  have herr := mul_le_mul_of_nonneg_right (W.log_error i) hmp.le
  have heq : x.s i / √(m : ℝ) * (m : ℝ) = x.s i * √(m : ℝ) := by
    field_simp
    rw [hsq]
  have hip : ((m : ℝ)^4)⁻¹ * m ≤ 1 := by
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).2 (by simpa using pow_le_pow_right₀ h.m_one (show 1 ≤ 4 by norm_num))
  have hfloor := mul_le_mul_of_nonneg_right (x.floor i) hsqrt.le
  have hmean := mul_le_mul_of_nonneg_left (W.S_le_mean hm) (sub_nonneg.2 ha1.le)
  have hK := W.log_K_ge he
  have hbig : 0 < 3 * log ((m : ℝ)+1) + log W.K - W.S + log (W.u i : ℝ) * m := by
    rw [sub_mul, heq] at herr
    nlinarith only [herr, hip, hfloor, hmean, hK, h.logLarge]
  unfold cOrdLog
  have hp := div_pos hbig hmp
  rwa [add_div, mul_div_cancel_right₀ _ hmp.ne'] at hp

private theorem logFull_bounds (ha : 0 ≤ a) (hS : 0 < W.S)
    (hOrd : W.cOrdLog < 0) (hm : 0 < m)
    {w : ℚ} (hw : (W.κ : ℚ) ≤ w) (hw₀ : w ≤ W.w₀) :
    W.cOrdLog < W.cFullLog w ∧ W.cFullLog w ≤ 3*log ((m : ℝ)+1)/((m : ℝ)+1) := by
  have hκ : 0 < (W.κ : ℝ) := by exact_mod_cast W.κ_pos hS
  have hK : 0 < (W.K : ℝ) := by exact_mod_cast W.K_pos ha
  have hwR : (W.κ : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hwb : (w : ℝ) ≤ (W.w₀ : ℝ) := by exact_mod_cast hw₀
  have hwpos := hκ.trans_le hwR
  have hnneg : 0 ≤ log ((w : ℝ) / W.κ) := log_nonneg ((le_div_iff₀ hκ).2 (by linarith))
  have hwlog : log ((w : ℝ) / W.κ) ≤ W.S - log W.K := by
    unfold w₀ at hwb
    push_cast at hwb
    rw [W.U_real] at hwb
    have hb : (w : ℝ) / W.κ ≤ exp W.S / W.K := by
      apply (div_le_iff₀ hκ).2
      convert hwb using 1
      ring
    have hl := log_le_log (div_pos hwpos hκ) hb
    rwa [log_div (exp_ne_zero _) hK.ne', log_exp] at hl
  constructor
  · have hOrdEq : W.cOrdLog * (m : ℝ) = 3*log ((m : ℝ)+1) + log W.K - W.S :=
      div_mul_cancel₀ _ (by positivity)
    unfold cFullLog
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith [hOrdEq]
  · unfold cFullLog
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem strict_gap_of_logs
    (h : WeightScale m a d D) {c : ℝ} (hc : 0 < c)
    (hlog : log c ≤ 3 * log ((m : ℝ)+1) / m) :
    ∀ i j, i < j → c * (W.u i : ℝ) * (W.xCast i : ℝ) < (W.xCast j : ℝ) := by
  have hm : 0 < (m : ℝ) := by linarith [h.m_one]
  have hlogp : 0 < log ((m : ℝ)+1) := log_pos (by linarith)
  have hmargin : 3 * log ((m : ℝ)+1) / m < prefixGap m := by
    unfold prefixGap
    rw [show 7 * log ((m : ℝ)+1) / (2 * m) = (7/2) * log ((m : ℝ)+1) / m by ring]
    exact div_lt_div_of_pos_right (by linarith) hm
  intro i j hij
  have hxi : 0 < (W.xCast i : ℝ) := by rw [xCast_real]; exact (by positivity : 0 < (m : ℝ)^2).trans_le (x.high i)
  have hxj : 0 < (W.xCast j : ℝ) := by rw [xCast_real]; exact (by positivity : 0 < (m : ℝ)^2).trans_le (x.high j)
  have hu : 0 < (W.u i : ℝ) := by exact_mod_cast W.u_pos i
  apply (log_lt_log_iff (by positivity) hxj).mp
  rw [log_mul (by positivity) hxi.ne', log_mul hc.ne' hu.ne', xCast_real, xCast_real]
  linarith [x.gap i j hij, W.log_le i]

private theorem real_tests (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) (hD : 0 < D)
    (h : WeightScale m a d D) :
    0 < W.K ∧ 0 < W.κ ∧ (W.κ : ℚ) ≤ W.w₀ ∧ W.GapAt W.cOrd ∧
    ∀ w : ℚ, (W.κ : ℚ) ≤ w → w ≤ W.w₀ → W.GapAt (W.cFull w) ∧ W.FullAt w (W.cFull w) := by
  have hmR : 0 < (m : ℝ) := by linarith [h.m_one]
  have hm : 0 < m := by exact_mod_cast hmR
  obtain ⟨hS, he, hOrd, hOrdUp⟩ := W.logOrd_bounds ha ha1 hd h
  have hK : 0 < (W.K : ℝ) := by exact_mod_cast W.K_pos ha.le
  have hκ : 0 < (W.κ : ℝ) := by exact_mod_cast W.κ_pos hS
  have hU : 0 < (W.U : ℝ) := by exact_mod_cast W.U_pos
  have hpower : ((m : ℝ)+1) * W.K < W.cOrd ^ m * (W.U : ℝ) := by
    rw [W.cOrd_power hm ha.le]
    apply mul_lt_mul_of_pos_right _ hK
    nlinarith [h.m_one, sq_nonneg ((m : ℝ)+1),
      mul_pos (show 0 < (m : ℝ)+1 by positivity) (show 0 < ((m : ℝ)+1)^2 - 1 by nlinarith [h.m_one])]
  have hrat (i : Fin m) {c : ℝ} (hc : 0 < c) (hcl : W.cOrdLog ≤ log c) :
      1 < c * (W.u i : ℝ) := by
    have hu : 0 < (W.u i : ℝ) := by exact_mod_cast W.u_pos i
    apply (log_lt_log_iff zero_lt_one (mul_pos hc hu)).mp
    rw [log_one, log_mul hc.ne' hu.ne']
    linarith [W.logOrd_ratio ha ha1 h he i]
  refine ⟨W.K_pos ha.le, W.κ_pos hS, W.κ_le_w₀ ha.le ha1.le,
    ⟨exp_pos _, fun i => hrat i (exp_pos _) (by simp [cOrd]),
      W.strict_gap_of_logs h (exp_pos _) (by simpa [cOrd] using hOrdUp), hpower⟩, ?_⟩
  intro w hw hw₀
  have hwp : 0 < w := (show 0 < (W.κ : ℚ) by exact_mod_cast W.κ_pos hS).trans_le hw
  have hwR : 0 < (w : ℝ) := by exact_mod_cast hwp
  obtain ⟨hlow, hup⟩ := W.logFull_bounds ha.le hS hOrd hm hw hw₀
  have hexp : W.cOrd < W.cFull w := exp_lt_exp.mpr hlow
  have hFullUp : W.cFullLog w ≤ 3 * log ((m : ℝ)+1) / m :=
    hup.trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (log_nonneg (by linarith))) hmR (by linarith))
  refine ⟨⟨exp_pos _, fun i => hrat i (exp_pos _) (by simpa [cFull] using hlow.le),
    W.strict_gap_of_logs h (exp_pos _) (by simpa [cFull] using hFullUp),
    hpower.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) hexp.le _) hU.le)⟩,
    ⟨hwp, W.κ_pos hS, ?_, ?_⟩⟩
  · intro i
    have hroot : √(m : ℝ) ≤ m := (sqrt_le_iff.2 ⟨hmR.le, by nlinarith [h.m_one]⟩)
    have hlog2 : 0 < log 2 := log_pos (by norm_num)
    have hc2 : W.cFull w ≤ 2 := by
      unfold cFull
      rw [← exp_log (show (0 : ℝ) < 2 by norm_num), exp_le_exp]
      apply hFullUp.trans
      apply (div_le_iff₀ hmR).2
      linarith [h.logTwo, mul_le_mul_of_nonneg_left hroot (show 0 ≤ log 2/2 by positivity),
        mul_nonneg hlog2.le hmR.le]
    have hκbound : (W.κ : ℝ) ≤ D * (m : ℝ) + 1 := by
      have hs := (W.S_bounds hm).2
      have hh := mul_le_mul_of_nonneg_left hroot hD.le
      linarith [W.κ_lt]
    rw [xCast_real]
    exact ((mul_le_mul_of_nonneg_right hc2 hκ.le).trans
      (mul_le_mul_of_nonneg_left hκbound (by norm_num))).trans_lt (h.high.trans_le (x.high i))
  · rw [W.cFull_power ha.le hS hwp]
    have hbase : ((m : ℝ)+1)^2 < ((m : ℝ)+1)^3 := by
      nlinarith [mul_pos (show 0 < (m : ℝ) by positivity) (show 0 < ((m : ℝ)+1)^2 by positivity)]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hbase hK) (div_pos hwR hκ)

theorem eventually_real_tests (ha : 0 < a) (ha1 : a < 1/2) (hd : 0 < d) (hD : d < D) :
    ∀ᶠ m : ℕ in atTop, ∀ (x : MixedTuple m a d D) (W : MixedWeights x),
      0 < W.K ∧ 0 < W.κ ∧ (W.κ : ℚ) ≤ W.w₀ ∧ W.GapAt W.cOrd ∧
      ∀ w : ℚ, (W.κ : ℚ) ≤ w → w ≤ W.w₀ → W.GapAt (W.cFull w) ∧ W.FullAt w (W.cFull w) := by
  have ha' : a < 1 := by linarith
  filter_upwards [eventually_weightScale ha ha' hd (hd.trans hD)] with m h x W
  exact W.real_tests ha ha' hd (hd.trans hD) h

end MixedWeights

end

end PiClose

#print axioms PiClose.MixedWeights.eventually_real_tests
