import AssemblyMixed

open Finset Filter Real PiExchange
open scoped Topology

namespace PiClose

noncomputable section

structure MixedWeights {m : ℕ} {a d D : ℝ} (x : MixedTuple m a d D) where
  u : Fin m → ℚ
  one_le_u : ∀ i, 1 ≤ u i
  log_le : ∀ i, log (u i : ℝ) ≤ x.s i / √m
  log_error : ∀ i, x.s i / √m - log (u i : ℝ) ≤ ((m : ℝ)^4)⁻¹

namespace MixedWeights

variable {m : ℕ} {a d D : ℝ} {x : MixedTuple m a d D}

theorem exists_weights (x : MixedTuple m a d D) : Nonempty (MixedWeights x) := by
  classical
  have h (i : Fin m) : ∃ u : ℚ, 1 ≤ u ∧
      log (u : ℝ) ≤ x.s i / √m ∧ x.s i / √m - log (u : ℝ) ≤ ((m : ℝ)^4)⁻¹ := by
    let s := x.s i / √m
    let e := ((m : ℝ)^4)⁻¹
    have hm : 0 < m := i.pos
    have he : 0 < e := by positivity
    have hs : 0 ≤ s := div_nonneg (x.bounded i).2.2.1 (sqrt_nonneg _)
    by_cases hse : s ≤ e
    · exact ⟨1, le_rfl, by simpa using hs, by simpa using hse⟩
    · obtain ⟨u, hlo, hhi⟩ := exists_rat_btwn (show exp (s-e) < exp s by
        apply exp_lt_exp.mpr
        linarith)
      have h1 : 1 ≤ (u : ℝ) := (one_le_exp (by linarith)).trans hlo.le
      have hup := log_le_log (show 0 < (u : ℝ) by linarith) hhi.le
      have hlow := log_le_log (exp_pos _) hlo.le
      rw [log_exp] at hup hlow
      exact ⟨u, by exact_mod_cast h1, hup, by linarith⟩
  choose u hu using h
  exact ⟨⟨u, fun i => (hu i).1, fun i => (hu i).2.1, fun i => (hu i).2.2⟩⟩

variable (W : MixedWeights x)

def S : ℝ := ∑ i, log (W.u i : ℝ)

def K : ℕ := ⌊exp (a * W.S)⌋₊

def κ : ℕ := ⌈W.S⌉₊

def U : ℚ := ∏ i, W.u i

def w₀ : ℚ := (W.κ : ℚ) * W.U / W.K

def xCast (_W : MixedWeights x) (i : Fin m) : ℚ := (⌈log (x.q i)⌉₊ : ℕ)

def cOrdLog : ℝ := (3 * log ((m : ℝ)+1) + log W.K - W.S) / m

def cFullLog (w : ℚ) : ℝ :=
  (3 * log ((m : ℝ)+1) + log W.K - W.S + log ((w : ℝ) / W.κ)) / ((m : ℝ)+1)

def cOrd : ℝ := exp W.cOrdLog

def cFull (w : ℚ) : ℝ := exp (W.cFullLog w)

theorem u_pos (i : Fin m) : 0 < W.u i := zero_lt_one.trans_le (W.one_le_u i)

theorem xCast_real (i : Fin m) : (W.xCast i : ℝ) = weight (x.q i) := by
  simp [xCast, weight]

theorem U_pos : 0 < W.U := prod_pos fun i _ => W.u_pos i

theorem U_real : (W.U : ℝ) = exp W.S := by
  rw [S, exp_sum]
  simp only [U, Rat.cast_prod]
  exact prod_congr rfl fun i _ => (exp_log (by exact_mod_cast W.u_pos i)).symm

theorem S_nonneg : 0 ≤ W.S := sum_nonneg fun i _ => log_nonneg (by exact_mod_cast W.one_le_u i)

theorem K_pos (ha : 0 ≤ a) : 0 < W.K := by
  have hk : 1 ≤ W.K := Nat.le_floor (by
    norm_num
    exact mul_nonneg ha W.S_nonneg)
  omega

theorem K_le : (W.K : ℝ) ≤ exp (a * W.S) := Nat.floor_le (exp_nonneg _)

theorem log_K_le (ha : 0 ≤ a) : log W.K ≤ a * W.S := by
  simpa using log_le_log (show 0 < (W.K : ℝ) by exact_mod_cast W.K_pos ha) W.K_le

/-- A factor of two suffices for the strict finite interpolation tests. -/
theorem log_K_ge (h : 2 ≤ exp (a * W.S)) : a * W.S - log 2 ≤ log W.K := by
  have hfloor : exp (a * W.S) < (W.K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhalf : exp (a * W.S) / 2 ≤ (W.K : ℝ) := by linarith
  have hl := log_le_log (show 0 < exp (a * W.S) / 2 by positivity) hhalf
  rwa [log_div (exp_ne_zero _) (by norm_num), log_exp] at hl

theorem κ_ge : W.S ≤ W.κ := Nat.le_ceil _

theorem κ_lt : (W.κ : ℝ) < W.S + 1 := Nat.ceil_lt_add_one W.S_nonneg

theorem κ_pos (hS : 0 < W.S) : 0 < W.κ := by
  exact_mod_cast hS.trans_le W.κ_ge

theorem w₀_pos (ha : 0 ≤ a) (hS : 0 < W.S) : 0 < W.w₀ := by
  unfold w₀
  have := W.κ_pos hS
  have := W.K_pos ha
  have := W.U_pos
  positivity

theorem κ_le_w₀ (ha : 0 ≤ a) (ha' : a ≤ 1) : (W.κ : ℚ) ≤ W.w₀ := by
  unfold w₀
  apply (le_div_iff₀ (show 0 < (W.K : ℚ) by exact_mod_cast W.K_pos ha)).2
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (show (W.K : ℝ) ≤ (W.U : ℝ) from W.K_le.trans (by
    rw [W.U_real, exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.2 ha') W.S_nonneg]))

theorem sum_scaled_s (hm : 0 < m) :
    (∑ i, x.s i / √(m : ℝ)) = PiMixedExponents.mean x.s * √(m : ℝ) := by
  have hs : 0 < √(m : ℝ) := by positivity
  have hsq : √(m : ℝ)^2 = (m : ℝ) := sq_sqrt (by positivity)
  rw [← sum_div, PiMixedExponents.mean]
  field_simp
  rw [hsq]

theorem S_le_mean (hm : 0 < m) :
    W.S ≤ PiMixedExponents.mean x.s * √(m : ℝ) := by
  rw [← sum_scaled_s (x := x) hm]
  exact sum_le_sum fun i _ => W.log_le i

theorem S_bounds (hm : 0 < m) :
    d * √(m : ℝ) - ((m : ℝ)^3)⁻¹ ≤ W.S ∧ W.S ≤ D * √(m : ℝ) := by
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < √(m : ℝ) := by positivity
  have hsq : √(m : ℝ)^2 = (m : ℝ) := sq_sqrt hmp.le
  have hsum := sum_scaled_s (x := x) hm
  have herror : (∑ _i : Fin m, ((m : ℝ)^4)⁻¹) = ((m : ℝ)^3)⁻¹ := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hl := sum_le_sum (s := univ) fun i _ => W.log_error i
  rw [sum_sub_distrib, hsum, herror] at hl
  have hu := sum_le_sum (s := univ) fun i _ => W.log_le i
  rw [hsum] at hu
  have hmean : PiMixedExponents.mean x.s ≤ D := by
    apply (div_le_iff₀ hmp).2
    calc
      _ ≤ ∑ _i : Fin m, D := sum_le_sum fun i _ => (x.bounded i).2.2.2
      _ = _ := by simp [mul_comm]
  unfold S
  exact ⟨by linarith [mul_le_mul_of_nonneg_right x.lower hs.le],
    hu.trans (mul_le_mul_of_nonneg_right hmean hs.le)⟩

theorem cOrd_power (hm : 0 < m) (ha : 0 ≤ a) :
    W.cOrd ^ m * (W.U : ℝ) = ((m : ℝ)+1)^3 * W.K := by
  rw [cOrd, ← exp_nat_mul, cOrdLog, mul_div_cancel₀ _ (by positivity), U_real, ← exp_add]
  rw [show 3 * log ((m : ℝ)+1) + log W.K - W.S + W.S =
    (3 : ℕ) * log ((m : ℝ)+1) + log W.K by norm_num]
  rw [exp_add, exp_nat_mul, exp_log (by positivity), exp_log (by exact_mod_cast W.K_pos ha)]

theorem cFull_power (ha : 0 ≤ a) (hS : 0 < W.S) {w : ℚ} (hw : 0 < w) :
    W.cFull w ^ (m+1) * (W.U : ℝ) = ((m : ℝ)+1)^3 * W.K * ((w : ℝ) / W.κ) := by
  rw [cFull, ← exp_nat_mul, Nat.cast_succ, cFullLog, mul_div_cancel₀ _ (by positivity), U_real, ← exp_add]
  rw [show 3 * log ((m : ℝ)+1) + log W.K - W.S + log ((w : ℝ) / W.κ) + W.S =
    (3 : ℕ) * log ((m : ℝ)+1) + log W.K + log ((w : ℝ) / W.κ) by push_cast; ring]
  have hκ : 0 < (W.κ : ℝ) := by exact_mod_cast W.κ_pos hS
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  rw [exp_add, exp_add, exp_nat_mul, exp_log (by positivity),
    exp_log (by exact_mod_cast W.K_pos ha), exp_log (div_pos hw' hκ)]

end MixedWeights

end

end PiClose

#print axioms PiClose.MixedWeights.exists_weights
