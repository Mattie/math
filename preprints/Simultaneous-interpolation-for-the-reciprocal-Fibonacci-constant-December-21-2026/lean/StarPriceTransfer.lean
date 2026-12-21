module

public import StarPriceOrbit
public import StarPriceAlignedGoal

@[expose] public section

open Polynomial Finset Filter Topology Thin

namespace FibFrame.Gates
open Packed

noncomputable def starGateY (j : ℕ) : ℂ := (starGateArg (j+1))⁻¹
noncomputable def starReverseAt (j : ℕ) : Block ℂ :=
  reverseT.map (eval₂RingHom plusComplex (starGateY j))

theorem starGateY_norm (j : ℕ) : ‖starGateY j‖ = Real.exp (-jetPhiLog*(2*(j:ℝ)+1)) := by
  rw [starGateY,norm_inv,starGateArg_norm,← Real.exp_neg]
  congr 1
  push_cast
  ring

theorem starGateY_tendsto : Tendsto starGateY atTop (𝓝 0) := by
  have hτ0 : plusComplex τ ≠ 0 := (map_ne_zero plusComplex).mpr τ_ne
  have hsmall : ‖(plusComplex τ)⁻¹‖ < 1 := by
    rw [norm_inv,show ‖plusComplex τ‖ = _ from plusComplex_tau_norm]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) jetPhiLog_pos))
  have he (j : ℕ) : starGateY j = ((plusComplex τ)⁻¹)^j*(starGateArg 1)⁻¹ := by
    rw [starGateY,starGateArg,starGateArg,pow_add,mul_assoc,mul_inv_rev,inv_pow,mul_comm]
  rw [show starGateY = _ from funext he]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsmall).mul_const ((starGateArg 1)⁻¹)

theorem starFactor_reflect {x : ℂ} (hx : x ≠ 0) :
    starFactor x = (reverseT.map (eval₂RingHom plusComplex x⁻¹)).scale (x^289) := by
  unfold starFactor
  rw [gate_eval_from_field,← reverseT_eval₂ plusComplex x hx]
  have he : (x⁻¹)^289*x^578 = x^289 := by
    rw [show 578 = 289+289 by decide,pow_add,← mul_assoc,← mul_pow,inv_mul_cancel₀ hx,one_pow,one_mul]
  apply Block.ext_parts <;> simp only [Block.scale,← mul_assoc,he]

def StarTransfer (w : ℕ → ℂ) : Prop :=
  ∀ j, (starReverseAt j).c+(starReverseAt j).d*w j =
    ((starReverseAt j).a+(starReverseAt j).b*w j)*w (j+1)

def StarInitial (w : ℕ → ℂ) : Prop :=
  ∀ v : ℂ × ℂ, ((starFactor (starGateArg 0)).act v).2 =
    w 0*((starFactor (starGateArg 0)).act v).1

def StarGerm (w : ℕ → ℂ) : Prop :=
  ∀ᶠ j : ℕ in atTop, w j = positiveJetValue (starGateY j)

noncomputable def starScalar (w : ℕ → ℂ) (j : ℕ) :=
  (starGateArg (j+1))^289*((starReverseAt j).a+(starReverseAt j).b*w j)

theorem starFactor_line (w : ℕ → ℂ) (ht : StarTransfer w) (j : ℕ) :
    (starFactor (starGateArg (j+1))).act (1,w j) =
      starScalar w j • (1,w (j+1)) := by
  rw [starFactor_reflect (starGateArg_ne _),Block.act_scale]
  have h := ht j
  change _ • (starReverseAt j).act (1,w j) = _
  rw [starScalar]
  apply Prod.ext <;> simp only [Block.act,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,h]
  ring

theorem star_direction_det (w : ℕ → ℂ) (ht : StarTransfer w) (j : ℕ) :
    ((starReverseAt j).a+(starReverseAt j).b*w j)*
      ((starReverseAt j).d-(starReverseAt j).b*w (j+1)) = (starReverseAt j).det := by
  have ht' := ht j
  calc
    _ = (starReverseAt j).a*(starReverseAt j).d-
        (starReverseAt j).b*
          (((starReverseAt j).a+(starReverseAt j).b*w j)*w (j+1)-(starReverseAt j).d*w j) := by ring
    _ = _ := by rw [← ht',add_sub_cancel_right]; rfl

theorem starProduct_line (w : ℕ → ℂ) (hbase : StarInitial w) (ht : StarTransfer w)
    (v : ℂ × ℂ) (j : ℕ) :
    (starProduct j).act v = ((starProduct j).act v).1 • (1,w j) := by
  induction j with
  | zero =>
    rw [starProduct_zero,Block.act_mul]
    apply Prod.ext
    · simp
    · simpa only [Prod.smul_snd,smul_eq_mul,mul_comm] using
        hbase ((starFactor ((plusComplex τ)⁻¹*starGateArg 0)).act v)
  | succ j ih =>
    rw [starProduct_succ,Block.act_mul]
    have he : (starFactor (starGateArg (j+1))).act ((starProduct j).act v) =
        (((starProduct j).act v).1*starScalar w j) • (1,w (j+1)) := by
      nth_rw 1 [ih]
      rw [Block.act_smul,starFactor_line w ht,smul_smul]
    rw [he]
    simp

theorem starProduct_first_step (w : ℕ → ℂ) (hbase : StarInitial w) (ht : StarTransfer w)
    (v : ℂ × ℂ) (j : ℕ) :
    ((starProduct (j+1)).act v).1 = ((starProduct j).act v).1*starScalar w j := by
  rw [starProduct_succ,Block.act_mul,starProduct_line w hbase ht v j,Block.act_smul,
    starFactor_line w ht j,smul_smul]
  simp

end FibFrame.Gates
