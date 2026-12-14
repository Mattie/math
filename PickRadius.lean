module

public import Adjust

@[expose] public section

namespace Multiplicity
open Polynomial Real
variable {p b : ℕ} [Fact p.Prime] {ρ : ℝ}

theorem minor_cap_g (g h : (PadicComplex p)[X]) (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    (hh : gn 1 h ≤ 1) : MinorCap g h ρ (gn ρ g) := by
  intro i j
  have ha (a b : ℕ) : ‖h.coeff a*g.coeff b‖*ρ^(a+b) ≤ gn ρ g := by
    rw [norm_mul,pow_add,mul_mul_mul_comm]
    apply (mul_le_of_le_one_left (by positivity)
      ((gn_index h0 h a).trans ((gn_shrink h0 h1 _).trans hh))).trans
    exact gn_index h0 _ _
  rw [minorVal,sub_eq_add_neg]
  apply (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)).trans
  rw [norm_neg,max_mul_of_nonneg _ _ (by positivity)]
  exact max_le (ha i j) (by rw [add_comm];exact ha j i)

theorem pick_radius (g h : (PadicComplex p)[X]) (hh : gn 1 h ≤ 1) (hb : 0 < b) :
    ∃ (ρ P T : ℝ), exp (-1/(b:ℝ)) ≤ ρ ∧ ρ ≤ 1 ∧ 1 ≤ T ∧ 0 ≤ P ∧ P ≤ gn ρ g ∧
      MinorCap g h ρ P ∧ P ≤ T*(ρ*gn ρ (pairW h g)) ∧
      MinorCap g h (exp (-1/(b:ℝ))) ((2*(b:ℝ))^2*exp 2*(P/T^2)) := by
  obtain ⟨i,j,hij⟩ := best_minor g h b
  let S := i+j
  let T := 2*(b:ℝ)+S
  let ρ := exp (-2/T)
  have ht : (1:ℝ) ≤ T := by
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
    unfold T;linarith [Nat.cast_nonneg (α := ℝ) S]
  have hr : 0 < ρ := exp_pos _
  refine ⟨ρ,minorVal g h i j*ρ^S,T,(tilt_interval (S := S) hb).1,(tilt_interval hb).2,
    ht,mul_nonneg (norm_nonneg _) (by positivity),minor_cap_g g h hr (tilt_interval hb).2 hh i j,fun l k => tilt_bound hb (norm_nonneg _) (hij l k),
    ?_,?_⟩
  · have hm := pair_minor hr h g i j
    rw [gn_mul hr,gn_X] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (by
      unfold T S;rw [Nat.cast_add];linarith [Nat.cast_nonneg (α := ℝ) b])
      (mul_nonneg hr.le (gn_nonneg hr _)))
  intro l k
  let t := l+k
  let U := 2*(b:ℝ)+t
  have hl : U^2 * exp (-1/(b:ℝ))^t ≤ (2*(b:ℝ))^2 * exp 2 * ρ^S := by
    have hu := tilt_max (by positivity : 0 ≤ U) (by positivity : 0 < 2*(b:ℝ))
    have he : -2/(2*(b:ℝ)) = -1/(b:ℝ) := by ring
    rw [he,show -1/(b:ℝ)*(2*b) = -2 by field_simp] at hu
    have hx : (-2/T)*T ≤ (-2/T)*S := mul_le_mul_of_nonpos_left
      (by unfold T;linarith [Nat.cast_nonneg (α := ℝ) b]) (by apply div_nonpos_of_nonpos_of_nonneg <;> linarith)
    have hT : T ≠ 0 := by linarith
    rw [div_mul_cancel₀ _ hT] at hx
    rw [← exp_nat_mul,mul_comm (t:ℝ)]
    have hy : U^2 * exp (-1/(b:ℝ)*t) ≤ (2*(b:ℝ))^2 := by
      apply le_of_mul_le_mul_right _ (exp_pos (-2))
      rw [mul_assoc,← exp_add,show -1/(b:ℝ)*t + -2 = -1/(b:ℝ)*U by unfold U;field_simp;ring]
      exact hu
    unfold ρ
    rw [← exp_nat_mul,mul_comm (S:ℝ)]
    rw [mul_assoc,← exp_add]
    exact hy.trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_exp_iff.mpr (by linarith)))
  have h' : minorVal g h l k ≤ (minorVal g h i j/T^2)*U^2 :=
    (div_le_iff₀ (by positivity : 0 < U^2)).mp (hij l k)
  apply (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ exp (-1/(b:ℝ))^(l+k))).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl (div_nonneg
    (show 0 ≤ minorVal g h i j from norm_nonneg _) (sq_nonneg T))).trans (by exact le_of_eq (by ring))
end Multiplicity
