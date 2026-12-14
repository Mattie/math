module

public import RankThree
public import Radius

@[expose] public section

namespace Multiplicity
open Real
variable {b k H p e j : ℕ} [hp : Fact p.Prime] {y α A ρ V : ℝ}

theorem log_width (hb : 0 < b) : log (widthCost b) ≤ 2*log b + 4 := by
  rw [widthCost,log_mul (by positivity) (by positivity),log_pow,
    log_mul (by norm_num) (by positivity),log_exp]
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem rank_log (hb : 0 < b) (hk : k+3+b ≤ H+b)
    (hρ : exp (-1/(b:ℝ)) ≤ ρ)
    (h : ρ^H * exp (-V) * (exp (-y))^(k+3) ≤
      ρ^(k+3) * (exp (-y))^(H+b) * (exp (-y))^b * widthCost b * exp 2) :
    (y-1/b)*((H:ℝ)+2*b-k-3) ≤ V + 2*log b + 6 := by
  have h0 := (exp_pos _).trans_le hρ
  have hc := zero_lt_one.trans_le (width_one hb)
  have hl := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_pow,log_exp,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp,log_pow,log_exp,log_exp] at hl
  push_cast at hl
  have hx := log_le_log (exp_pos _) hρ
  rw [log_exp,neg_div] at hx
  have hn : (k:ℝ)+3 ≤ H := by exact_mod_cast (show k+3 ≤ H by omega)
  have h' := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hn)
  have he : 1/(b:ℝ)*b = 1 := div_mul_cancel₀ _ (by positivity)
  linarith only [hl,h',he,log_width hb]

noncomputable def err3 (A L : ℝ) :=
  6 + (1/A+1) * (4*(2*A+L+8)/A)

theorem slope_three {B L U d : ℝ} (ha : 0 < A) (hL : 0 < L) (hb : 1 ≤ B)
    (hy : A/2 ≤ y) (hc : (A-y)*B ≤ 1/A) (hb' : 4/A ≤ B)
    (hu : U ≤ 2*A*B+L+2*B) (hd : 0 ≤ d) (h : (y-1/B)*d ≤ U+6) :
    A*d ≤ U + err3 A L := by
  have h0 := zero_lt_one.trans_le hb
  have h1 : 1/B ≤ A/4 := by
    rw [div_le_iff₀ ha] at hb'
    rw [div_le_iff₀ h0];nlinarith
  have hx : A/4*d ≤ (2*A+L+8)*B := by
    have he := mul_le_mul_of_nonneg_right (by linarith : A/4 ≤ y-1/B) hd
    nlinarith
  have hd' : d ≤ (4*(2*A+L+8)/A)*B := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha];linarith
  have he : A-(y-1/B) ≤ (1/A+1)/B := by
    rw [le_div_iff₀ h0];linarith [div_mul_cancel₀ (1:ℝ) h0.ne']
  have hh := mul_le_mul he hd' hd (by positivity)
  rw [show (1/A+1)/B*(4*(2*A+L+8)/A*B) = (1/A+1)*(4*(2*A+L+8)/A) by field_simp] at hh
  rw [err3];linarith
end Multiplicity
