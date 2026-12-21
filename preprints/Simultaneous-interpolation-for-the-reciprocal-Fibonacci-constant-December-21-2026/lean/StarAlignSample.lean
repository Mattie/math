module

public import StarAlignBinet

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped Topology

noncomputable section

namespace FibFrame.Packed

def starA (y : ℂ) : ℂ := starSum starX starQ y
def starB (y : ℂ) : ℂ := starX*y^7*starOtherSum starX starQ y
def starSlope (y : ℂ) : ℂ := starB y / starA y

theorem star_norm_pow_le (n : ℕ) : ‖starQ^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (starQ_le.trans (by norm_num))

private theorem star_other_succ {y : ℂ} (hy : ‖y‖ ≤ 1) (r : ℕ) :
    starOther starX starQ y (r+1) = starStepFamily starX starQ y 1 r * starOther starX starQ y r := by
  unfold starOther starStepFamily
  rw [starTerm]
  unfold starStep
  have h₁ := star_factor_ne starQ_le (by norm_num : ‖(1:ℂ)‖ ≤ 1) (by omega : 1 ≤ r+1) 1
  have h₂ := star_factor_ne starQ_le hy (by omega : 1 ≤ r+2) 28
  have h₃ := star_factor_ne starQ_le hy (by omega : 1 ≤ r+3) 28
  simp only [pow_one,mul_one] at h₁
  have ha : r+1+1 = r+2 := by omega
  have hb : r+1+2 = r+3 := by omega
  rw [ha,hb]
  field_simp [h₁,h₂,h₃]

private theorem star_sample_term_left (n r : ℕ) :
    (term (6*(2*n)) n (2*n) r : ℂ) =
      (term (6*(2*n)) n (2*n) 0 : ℂ) * starTerm starX starQ (starQ^n) r := by
  induction r with
  | zero => simp [starTerm]
  | succ r ih =>
    have hh := star_binomial_step n 0 r
    simp only [Nat.add_zero] at hh
    rw [hh, starTerm]
    simp only [Nat.add_zero,starStepFamily,starStep] at ih ⊢
    rw [ih]
    ring

private theorem star_sample_term_right (n r : ℕ) :
    (term (6*(2*n)) n (2*n+1) r : ℂ) =
      (term (6*(2*n)) n (2*n) 0 : ℂ) * (starX*(starQ^n)^7) * starOther starX starQ (starQ^n) r := by
  induction r with
  | zero =>
    rw [star_binomial_first]
    simp only [starOther,starTerm,one_mul,Nat.zero_add]
    ring
  | succ r ih =>
    rw [star_binomial_step n 1 r, ih, star_other_succ (star_norm_pow_le n)]
    ring

theorem star_sample_pair (n : ℕ) :
    ((E n).1 : ℂ) = (term (6*(2*n)) n (2*n) 0 : ℂ)*starA (starQ^n) ∧
      ((E n).2 : ℂ) = (term (6*(2*n)) n (2*n) 0 : ℂ)*starB (starQ^n) := by
  have hs₀ := Complex.hasSum_ofReal.mpr (err_sum (6*(2*n)) n (2*n))
  have hs₁ := Complex.hasSum_ofReal.mpr (err_sum (6*(2*n)) n (2*n+1))
  simp only [Complex.ofReal_ratCast] at hs₀ hs₁
  have ht₀ := hs₀.tsum_eq
  have ht₁ := hs₁.tsum_eq
  constructor
  · change ((err (6*(2*n)) n (2*n) : ℝ):ℂ) = _
    rw [← ht₀]
    rw [tsum_congr (star_sample_term_left n),tsum_mul_left]
    rfl
  · change ((err (6*(2*n)) n (2*n+1) : ℝ):ℂ) = _
    rw [← ht₁]
    rw [tsum_congr (star_sample_term_right n),tsum_mul_left]
    simp only [starB,starOtherSum]
    ring

theorem star_sample_cross {n : ℕ} (hn : 2 ≤ n) :
    starA (starQ^n) * (slope n : ℂ) = starB (starQ^n) := by
  have h₀ := (star_sample_pair n).1
  have h₁ := (star_sample_pair n).2
  have he : ((E n).1 : ℂ) ≠ 0 := by exact_mod_cast E_ne n hn
  rw [slope,Complex.ofReal_div,← mul_div_assoc,div_eq_iff he,h₀,h₁]
  ring

end FibFrame.Packed
