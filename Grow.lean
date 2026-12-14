module

public import FactorLog

@[expose] public section

namespace Multiplicity
open Real Filter

noncomputable def size (m : ℕ) := ⌈log m⌉₊

theorem size_top : Tendsto size atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (b:ℝ))] with m hm
  exact_mod_cast (show (b:ℝ) ≤ (size m:ℝ) from hm.trans (Nat.le_ceil _))

theorem size_real : Tendsto (fun m => (size m:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp size_top

theorem size_large : ∀ᶠ m : ℕ in atTop, 1 ≤ log (log m) ∧
    log m ≤ size m ∧ (size m:ℝ) ≤ 2*log m ∧ log (size m) ≤ 2*log (log m) := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp h).eventually (eventually_ge_atTop 1)] with m hm h'
  change 1 ≤ log (m:ℝ) at hm
  change 1 ≤ log (log m) at h'
  have hs : log m ≤ size m := Nat.le_ceil _
  have e : (size m:ℝ) ≤ 2*log m := by
    unfold size;linarith [Nat.ceil_lt_add_one (zero_le_one.trans hm)]
  refine ⟨h',hs,e,?_⟩
  have hl := log_le_log (zero_lt_one.trans_le (hm.trans hs)) e
  rw [log_mul (by norm_num) (zero_lt_one.trans_le hm).ne'] at hl
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem size_cube (c : ℝ) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, c*(size m:ℝ)^3 < m := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_pow_log_id_atTop (n := 3)).def (by positivity : 0 < 1/(16*c)))
  filter_upwards [h,size_large,eventually_gt_atTop 0] with m hm hs hm0
  simp only [Real.norm_eq_abs,id_eq,Nat.abs_cast] at hm
  have he := (le_abs_self _).trans hm
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
  have h' := pow_le_pow_left₀ (Nat.cast_nonneg _) hs.2.2.1 3
  nlinarith only [he,mul_le_mul_of_nonneg_left h' hc.le,
    show 0 < (m:ℝ) by exact_mod_cast hm0]

theorem size_log (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ m : ℕ in atTop, c*log (size m) < (size m:ℝ) := by
  have h := size_real.eventually (isLittleO_log_id_atTop.def (by positivity : 0 < 1/(c+1)))
  filter_upwards [h,size_real.eventually (eventually_gt_atTop 1)] with m hm h1
  simp only [Real.norm_eq_abs,id_eq,Nat.abs_cast] at hm
  have he := (le_abs_self _).trans hm
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
  nlinarith [log_pos h1]
end Multiplicity
