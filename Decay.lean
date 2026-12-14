module

public import Normalized
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Multiplicity
open Real

theorem tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    log v ≤ log u + (v-u)/u := by
  have h := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne'] at h
  rw [sub_div,div_self hu.ne']
  linarith

theorem decay_exp {m a E : ℕ} {A y : ℝ}
    (hm : 1 ≤ (m:ℝ)) (he : 0 < (E:ℝ)) (hm' : log m ≤ E)
    (ha : 2*(a:ℝ)*E ≤ m) (hy : 1/(E:ℝ) ≤ A-y)
    (hc : (a:ℝ)*(E+1+A) + 4*E ≤ (E:ℝ)^2/2) :
    Decay m (E^3) a (exp (-y)) (exp (A-y)) (exp (-4*E)) := by
  intro S hs
  have h0 : 0 < (m:ℝ) := by linarith
  have hs' : (m:ℝ) + (E:ℝ)^3 ≤ S := by exact_mod_cast hs
  have hd : 0 ≤ (S:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast (show m ≤ S by omega))
  have hl : log ((S:ℝ)+1) ≤ E + 1 + ((S:ℝ)-m)/m := by
    have h := tangent h0 (by positivity : 0 < (S:ℝ)+1)
    have h1 : 1/(m:ℝ) ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
    rw [show (S:ℝ)+1-m = (S-m)+1 by ring,add_div] at h
    linarith
  have ha' : (a:ℝ)*(((S:ℝ)-m)/m) ≤ ((S:ℝ)-m)/(2*E) := by
    rw [← mul_div_assoc,div_le_div_iff₀ h0 (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ha hd]
  have hd' : (E:ℝ)^2/2 ≤ ((S:ℝ)-m)/(2*E) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hs']
  have hd'' := mul_le_mul_of_nonneg_left hy hd
  rw [← mul_div_assoc,mul_one,show ((S:ℝ)-m)/E = 2*(((S:ℝ)-m)/(2*E)) by ring] at hd''
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_div (by positivity) (by positivity),log_exp,log_exp,log_mul (by positivity) (by positivity),
    log_exp,log_pow,log_exp,Nat.cast_sub (by omega)]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a : (0:ℝ) ≤ a),hc,ha',hd',hd'']
end Multiplicity
