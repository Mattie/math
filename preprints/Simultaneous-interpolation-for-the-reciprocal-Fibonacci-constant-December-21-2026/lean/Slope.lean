module

public import Projective

@[expose] public section

set_option autoImplicit false
open MeasureScout Thin Polynomial
open scoped goldenRatio
noncomputable section
namespace FibFrame.Packed

def E (n : ℕ) : ℝ × ℝ :=
  (err (6*(2*n)) n (2*n),err (6*(2*n)) n (2*n+1))

def slope (n : ℕ) := (E n).2 / (E n).1

theorem E_ne (n : ℕ) (hn : 2 ≤ n) : (E n).1 ≠ 0 := by
  have hp : 0 < (lead (6*(2*n)) n (2*n):ℝ) := by exact_mod_cast lead_pos _ _ _
  exact abs_pos.mp (lt_of_lt_of_le (mul_pos (by norm_num) hp) (error_sandwich _ _ _ hn).1)

theorem slope_bound (n : ℕ) (hn : 2 ≤ n) : |slope n| ≤ 1 := by
  have hφ : 2 * phiExp (-2) ≤ 1 := by
    rw [phiExp, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      one_mul, two_mul,Real.exp_add,Real.exp_log Real.goldenRatio_pos]
    nlinarith [Real.goldenRatio_sq,Real.one_lt_goldenRatio]
  have h : 2 * phiExp (-((6*(2*n):ℕ):ℝ)-2*n) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (phiExp_mono ?_) (by norm_num : (0:ℝ) ≤ 2)) hφ
    push_cast
    have h' : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [slope,abs_div,div_le_iff₀ (abs_pos.mpr (E_ne n hn))]
  exact (err_shift _ _ _ hn).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

def realV (σ : GoldenField →+* ℝ) (n : ℕ) (u v : ℚ) := Prod.map σ σ (V n u v)

theorem realV_err (σ : GoldenField →+* ℝ) (n : ℕ) :
    E n = xi • realV σ n 1 0 - realV σ n 0 (-1) := by
  apply Prod.ext <;>
    simp only [E,realV,V,column,Prod.map_fst,Prod.map_snd,Rat.coe_castHom,map_ratCast,
      Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,stage,Nat.add_zero,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),err,Q,P,mul_comm xi]

theorem realV_transfer (σ : GoldenField →+* ℝ) (n : ℕ) (u v : ℚ) :
    (evalAt σ (goldenX n) T).act (realV σ n u v) =
      σ (factorT n) • realV σ (n+1) u v := by
  have h := congrArg (Prod.map σ σ) (transfer_T n u v)
  rw [Block.map_smul,Block.map_act] at h
  exact h

theorem act_sub (M : Block ℝ) (p q : ℝ × ℝ) :
    M.act (p-q) = M.act p - M.act q := by
  apply Prod.ext <;> simp [Block.act] <;> ring

theorem E_transfer (σ : GoldenField →+* ℝ) (n : ℕ) :
    (evalAt σ (goldenX n) T).act (E n) = σ (factorT n) • E (n+1) := by
  rw [realV_err σ n,realV_err σ (n+1),act_sub,Block.act_smul,realV_transfer,
    realV_transfer,smul_sub,smul_comm xi]

def Step (M : Block ℝ) (n : ℕ) : Prop :=
  M.a + M.b * slope n ≠ 0 ∧ M.c + M.d * slope n = (M.a + M.b * slope n)*slope (n+1)

theorem step_of_act (M : Block ℝ) (n : ℕ) (hn : 2 ≤ n) {k : ℝ} (hk : k ≠ 0)
    (h : M.act (E n) = k • E (n+1)) : Step M n := by
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg Prod.snd h
  simp only [Block.act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h₀ h₁
  have he := E_ne n hn
  have he' := E_ne (n+1) (by omega)
  have ha : M.a + M.b * slope n = k*(E (n+1)).1 / (E n).1 := by
    rw [← h₀,add_div,mul_div_cancel_right₀ _ he,mul_div_assoc,slope]
  have hb : M.c + M.d * slope n = k*(E (n+1)).2 / (E n).1 := by
    rw [← h₁,add_div,mul_div_cancel_right₀ _ he,mul_div_assoc,slope]
  rw [Step,ha,hb]
  exact ⟨div_ne_zero (mul_ne_zero hk he') he, by unfold slope; field_simp⟩

theorem minus_step (n : ℕ) (hn : 2 ≤ n) : Step (evalAt goldenEmbMinus (goldenX n) T) n :=
  step_of_act _ n hn (by simpa using goldenEmbMinus.injective.ne (factor_ne n))
    (E_transfer goldenEmbMinus n)

theorem plus_step (n : ℕ) (hn : 2 ≤ n) :
    Step (evalAt goldenEmbPlus (goldenX n)⁻¹ reverseT) n := by
  have hm := congrArg (Block.map goldenEmbPlus) (reverse_eval (goldenX n) (goldenX_nonzero n))
  rw [Block.map_scale] at hm
  have ht := E_transfer goldenEmbPlus n
  rw [evalAt,← hm,Block.act_scale] at ht
  have hz := goldenEmbPlus.injective.ne (pow_ne_zero 578 (goldenX_nonzero n))
  rw [map_zero] at hz
  have hk := goldenEmbPlus.injective.ne (factor_ne n)
  rw [map_zero] at hk
  apply step_of_act _ n hn (div_ne_zero hk hz)
  rw [div_eq_inv_mul,mul_smul,← ht,inv_smul_smul₀ hz]
  rfl

end FibFrame.Packed
