import AssemblyApprox
import MixedMajorization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Tail length estimates. No constant in this section depends on the base. -/
namespace PiClose
open PiExchange Real PiMixedExponents Filter
open scoped Topology
noncomputable section

def startAt (N : ℕ) : ℕ := ⌈(log N)^6⌉₊
def tailLen (N : ℕ) : ℝ := log N - log (startAt N)

theorem logN_top : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem startAt_top : Tendsto (fun N => (startAt N:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _)
    ((tendsto_pow_atTop (show 6 ≠ 0 by norm_num)).comp logN_top)

theorem tailLen_width (N : ℕ) : (tailLen N)^6 ≤ (startAt N:ℝ) ∨ tailLen N < 0 := by
  by_cases h : 0 ≤ tailLen N
  · left
    have hu : tailLen N ≤ log N := sub_le_self _ (log_natCast_nonneg _)
    exact le_trans (by gcongr : tailLen N ^ 6 ≤ (log N)^6) (Nat.le_ceil _)
  · exact .inr (lt_of_not_ge h)

theorem tailLen_ratio : Tendsto (fun N : ℕ => tailLen N / log N) atTop (𝓝 1) := by
  have lower : Tendsto (fun N : ℕ => 1 - 7 * (log (log N) / log N)) atTop (𝓝 1) := by
    have e : Tendsto (fun N : ℕ => log (log N) / log N) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logN_top
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (e.const_mul 7)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [logN_top.eventually (eventually_ge_atTop 2)] with N hN
    have hp : 0 < log N := by linarith
    have hs : 0 < (startAt N:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
    have hu : (startAt N:ℝ) ≤ (log N)^7 := by
      have h : (startAt N:ℝ) < (log N)^6 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : 1 ≤ (log N)^6 := one_le_pow₀ (by linarith)
      rw [show (7:ℕ)=6+1 from rfl,pow_succ]
      nlinarith
    have hle := log_le_log hs hu
    rw [log_pow] at hle
    unfold tailLen
    field_simp
    norm_num at hle
    linarith
  · filter_upwards [logN_top.eventually (eventually_gt_atTop 0)] with N hN
    exact (div_le_iff₀ hN).mpr (by simp [tailLen,log_natCast_nonneg])

theorem tailLen_top : Tendsto tailLen atTop atTop := by
  apply (logN_top.atTop_mul_pos (by norm_num : (0:ℝ) < 1) tailLen_ratio).congr'
  filter_upwards [logN_top.eventually (eventually_gt_atTop 0)] with n h
  exact mul_div_cancel₀ _ h.ne'

theorem startAt_lt : ∀ᶠ N in atTop, startAt N < N := by
  filter_upwards [tailLen_top.eventually (eventually_gt_atTop 0),
      startAt_top.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ)] with N h hx hn
  exact Nat.cast_lt.mp ((log_lt_log_iff hx (by positivity : (0:ℝ) < N)).mp (sub_pos.mp h))

/-- Retain the coefficient margin through restriction of the prefix
and removal of the extra piece at the right endpoint. -/
theorem strict_transfer {c : ℝ} (hc : 1/10 < c) :
    ∀ᶠ N : ℕ in atTop, (log N)^2 / 10 + 1 < c * (tailLen N)^2 := by
  have hsq : Tendsto (fun N : ℕ => (log N)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp logN_top
  have hle : 1/10 + 0 < c * (1:ℝ)^2 := by simpa using hc
  have h := Filter.Tendsto.eventually_lt
    ((hsq.const_div_atTop 1).const_add ((1:ℝ)/10)) ((tailLen_ratio.pow 2).const_mul c) hle
  filter_upwards [h,logN_top.eventually (eventually_gt_atTop 0)] with N hN h0
  rw [div_pow] at hN
  field_simp at hN ⊢
  linarith

#print axioms strict_transfer
end
end PiClose
