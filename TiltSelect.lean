module

public import Tilt

@[expose] public section

namespace Multiplicity
open Real Polynomial
variable {p b : ℕ} [Fact p.Prime]

theorem best_minor (g h : (PadicComplex p)[X]) (b : ℕ) :
    ∃ i j, ∀ l k, minorVal g h l k / (2*(b:ℝ)+((l+k:ℕ):ℝ))^2 ≤
      minorVal g h i j / (2*(b:ℝ)+((i+j:ℕ):ℝ))^2 := by
  let N := max g.natDegree h.natDegree
  let U := Finset.range (N+1)
  have hu : U.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨⟨i,j⟩,_,hi⟩ := Finset.exists_max_image (U ×ˢ U)
    (fun a : ℕ × ℕ => minorVal g h a.1 a.2 / (2*(b:ℝ)+((a.1+a.2:ℕ):ℝ))^2) (hu.product hu)
  refine ⟨i,j,fun l k => ?_⟩
  by_cases hx : l ≤ N ∧ k ≤ N
  · exact hi (l,k) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simpa using hx.1),
      Finset.mem_range.mpr (by simpa using hx.2)⟩)
  have hz (a : ℕ) (ha : N < a) : g.coeff a = 0 ∧ h.coeff a = 0 :=
    ⟨coeff_eq_zero_of_natDegree_lt ((le_max_left _ _).trans_lt ha),
      coeff_eq_zero_of_natDegree_lt ((le_max_right _ _).trans_lt ha)⟩
  have e : minorVal g h l k = 0 := by
    rcases (show N < l ∨ N < k by omega) with hh|hh
    · simp [minorVal,(hz _ hh).1,(hz _ hh).2]
    simp [minorVal,(hz _ hh).1,(hz _ hh).2]
  rw [e,zero_div]
  exact div_nonneg (norm_nonneg _) (sq_nonneg _)

theorem tilt_interval {S : ℕ} (hb : 0 < b) :
    exp (-1/(b:ℝ)) ≤ exp (-2/(2*(b:ℝ)+S)) ∧ exp (-2/(2*(b:ℝ)+S)) ≤ 1 := by
  rw [exp_le_exp,exp_le_one_iff,div_le_div_iff₀ (by positivity) (by positivity)]
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) S],div_nonpos_of_nonpos_of_nonneg
    (by norm_num) (by positivity)⟩

theorem select_minor (g h : (PadicComplex p)[X]) (hb : 0 < b) :
    ∃ (ρ P T : ℝ), exp (-1/(b:ℝ)) ≤ ρ ∧ ρ ≤ 1 ∧ 1 ≤ T ∧ 0 ≤ P ∧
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
    ht,mul_nonneg (norm_nonneg _) (by positivity),fun l k => tilt_bound hb (norm_nonneg _) (hij l k),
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
