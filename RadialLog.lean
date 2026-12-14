module

public import Radius

@[expose] public section

namespace Multiplicity
open Real
variable {m k a H n : ℕ} {y A P V g : ℝ}

theorem radial_log (hp : 0 < P)
    (h : RadialResult m k a H (exp (-y)) P (exp (-V))) :
    y*((m:ℝ)-k-a) ≤ log P ∨
      y*((m:ℝ)-k-a+|(H:ℝ)-m|) ≤ V + log P := by
  have hd : ((H-m+(m-H):ℕ):ℝ) = |(H:ℝ)-m| := by
    rw [Nat.cast_add]
    rcases le_total H m with hh|hh
    · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero,zero_add,Nat.cast_sub hh,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hh)),neg_sub]
    rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero,add_zero,Nat.cast_sub hh,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hh))]
  rcases h with h|h
  · left
    have he := log_le_log (by positivity) h
    rw [log_pow,log_exp,log_mul (by positivity) hp.ne',log_pow,log_exp,Nat.cast_add] at he
    linarith
  right
  have he := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow,log_exp,
    log_mul hp.ne' (by positivity),log_pow,log_exp,Nat.cast_add,Nat.cast_add m,hd] at he
  linarith

theorem radial_save {E : ℝ} (ha : 0 < A) (he : 0 < E)
    (hy : A/2 ≤ y) (hy' : A-y ≤ 2/E)
    (hv : 0 ≤ V) (hv' : V ≤ 2*E) (hg : 0 ≤ g) (hg' : V/A-|(H:ℝ)-m| ≤ g)
    (h : y*((m:ℝ)-k-a) ≤ log P ∨ y*((m:ℝ)-k-a+|(H:ℝ)-m|) ≤ V + log P) :
    y*((m:ℝ)-k-a-g) ≤ 4/A + log P := by
  have hy0 : 0 < y := by linarith
  have he' : V ≤ y*(V/A) + 4/A := by
    have ht := mul_le_mul_of_nonneg_right hy' hv
    have hu : 2/E*V ≤ 4 := by rw [div_mul_eq_mul_div,div_le_iff₀ he];linarith
    field_simp
    linarith
  rcases h with h|h
  · linarith [mul_nonneg hy0.le hg,show 0 < 4/A by positivity]
  linarith [mul_le_mul_of_nonneg_left hg' hy0.le]
end Multiplicity
