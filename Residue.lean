module

public import Residual

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p : ℕ} [Fact p.Prime] {g : (PadicComplex p)[X]} {i : ℕ}

theorem residue_small (hg : gn 1 g = 1) (z : (PadicComplex p)[X]) (N i : ℕ) :
    ‖(g^N * (X * pairW g z)).coeff ((N+2)*i)‖ ≤
      ‖((N+2:ℕ):PadicComplex p)‖ * gn 1 z := by
  have hn := gn_nonneg one_pos z
  have he : g^N * (X * pairW g z) =
      ep (g^(N+1)*z) - g^N * (C ((N+2:ℕ):PadicComplex p) * (ep g*z)) := by
    rw [clear_power,mul_add,add_sub_cancel_right]
  rw [he, coeff_sub, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_neg]
  apply max_le
  · rw [ep_coeff,norm_mul,Nat.cast_mul,norm_mul,mul_comm _ (gn 1 z)]
    apply mul_le_mul
    · apply (coeff_gn _ _).trans
      rw [gn_mul one_pos,gn_pow one_pos,hg,one_pow,one_mul]
    · exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
    · positivity
    exact hn
  apply (coeff_gn _ _).trans
  rw [gn_mul one_pos,gn_pow one_pos,hg,one_pow,one_mul,gn_mul one_pos,gn_C,gn_mul one_pos]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hn ((gn_ep g).trans hg.le)) (norm_nonneg _)

theorem residue_lower (hg : gn 1 g = 1) (z : (PadicComplex p)[X]) (a : PadicComplex p) :
    ‖a‖ ≤ gn 1 (X * pairW g z + C a * g^2) := by
  by_cases ha : a = 0
  · rw [ha,norm_zero];exact gn_nonneg one_pos _
  have hn := gn_nonneg one_pos z
  obtain ⟨N,hN⟩ := tiny_nat p (div_pos (norm_pos_iff.mpr ha) (show 0 < gn 1 z+1 by linarith))
  rw [lt_div_iff₀ (by linarith)] at hN
  obtain ⟨i,_,hi⟩ := poly_last one_pos (show g ≠ 0 by intro h;rw [h,gn_zero] at hg;norm_num at hg)
  have h' : Last ((g^(N+2):(PadicComplex p)[X]):PowerSeries (PadicComplex p)) 1 ((N+2)*i) := by
    rw [coe_pow]; exact hi.pow one_pos _
  have h0 : ‖(C a*g^(N+2)).coeff ((N+2)*i)‖ = ‖a‖ := by
    rw [coeff_C_mul,norm_mul,peak h',gn_pow one_pos,hg,one_pow,mul_one]
  have h1 := (residue_small hg z N i).trans_lt
    (show ‖((N+2:ℕ):PadicComplex p)‖ * gn 1 z < ‖a‖ by linarith [norm_nonneg ((N+2:ℕ):PadicComplex p)])
  have h2 := coeff_gn (g^N*(X*pairW g z + C a*g^2)) ((N+2)*i)
  rw [gn_mul one_pos,gn_pow one_pos,hg,one_pow,one_mul,mul_add, mul_left_comm _ (C a) _,
    ← pow_add,coeff_add,dom_add (h1.trans_eq h0.symm),h0] at h2
  exact h2

theorem residue_twist (hg : gn 1 g = 1) {F : (PadicComplex p)[X]} (hf : gn 1 (F-g) < 1)
    (z : (PadicComplex p)[X]) (a : PadicComplex p) :
    ‖a‖ ≤ gn 1 (X*pairW g z + C a*(g*F)) := by
  by_cases ha : a = 0
  · rw [ha,norm_zero];exact gn_nonneg one_pos _
  have h := residue_lower hg z a
  rw [show X*pairW g z + C a*g^2 =
    X*pairW g z + C a*(g*F) - C a*(g*(F-g)) by ring] at h
  apply (le_max_iff.mp (h.trans (gn_sub one_pos _ _))).resolve_right
  rw [gn_mul one_pos,gn_mul one_pos,gn_C,hg,one_mul]
  exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hf).not_ge

#print axioms residue_twist
end Multiplicity
