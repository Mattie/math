module

public import Normalize
public import VandNorm

@[expose] public section

namespace Multiplicity
open Real
variable (p : ℕ) [hp : Fact p.Prime]

theorem log_prime : 0 < log p := log_pos (by exact_mod_cast hp.out.one_lt)

theorem norm_exp (h : ℕ) (hh : 0 < h) :
    ‖(h:PadicComplex p)‖ = exp (-(padicValNat p h:ℝ)*log p) := by
  have h0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have he := norm_diff p hh
  rw [Nat.cast_zero,zero_sub,norm_neg,Nat.sub_zero,rpow_def_of_pos h0,mul_comm] at he
  exact he

theorem norm_radius (q : ℚ) : ∃ z : PadicComplex p, ‖z‖ = exp ((q:ℝ)*log p) := by
  let x : PadicComplex p := (p:PadicComplex p)⁻¹
  have h0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hx : ‖x‖ = p := by
    have h := norm_exp p p hp.out.pos
    rw [padicValNat.self hp.out.one_lt,Nat.cast_one,neg_one_mul,exp_neg,exp_log h0] at h
    rw [show x = (p:PadicComplex p)⁻¹ from rfl,norm_inv,h,inv_inv]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x^q.num) q.den_pos
  refine ⟨z,?_⟩
  apply pow_left_inj₀ (norm_nonneg _) (exp_pos _).le q.den_pos.ne' |>.mp
  rw [← norm_pow,hz,norm_zpow,hx,← Real.exp_nat_mul]
  rw [← Real.rpow_intCast,Real.rpow_def_of_pos h0,Rat.cast_def]
  have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  congr 1
  field_simp

theorem radius_between {a b : ℝ} (h : a < b) :
    ∃ (y : ℝ) (z : PadicComplex p), a < y ∧ y < b ∧ ‖z‖ = exp y := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (div_lt_div_of_pos_right h (log_prime p))
  obtain ⟨z,hz⟩ := norm_radius p q
  exact ⟨_,z,(div_lt_iff₀ (log_prime p)).mp hq,(lt_div_iff₀ (log_prime p)).mp hq',hz⟩
end Multiplicity
