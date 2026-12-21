module

public import StarPrice
public import CleanEntries

@[expose] public section

open Polynomial Finset FibonacciMass Thin
open scoped goldenRatio BigOperators

namespace FibFrame.Gates
open Packed

noncomputable def starGateArg (j : ℕ) : ℂ := plusComplex τ^j*plusOrderComplex Packed.beta

theorem starGateArg_step (j : ℕ) : starGateArg (j+1) = plusComplex τ*starGateArg j := by
  simp only [starGateArg,pow_succ',mul_assoc]

theorem starGateArg_norm (j : ℕ) : ‖starGateArg j‖ = Real.exp (jetPhiLog*(2*(j:ℝ)-1)) := by
  have hb : ‖plusOrderComplex Packed.beta‖ = Real.exp (-jetPhiLog) := by
    have hh := starPoint_real_formula 0
    change (plusComplex τ)^1*plusOrderComplex Packed.beta = (plusComplex τ)^1*(-(φ⁻¹:ℝ):ℂ) at hh
    have he := mul_left_cancel₀ (pow_ne_zero 1 (map_ne_zero plusComplex |>.mpr τ_ne)) hh
    rw [he,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Real.goldenRatio_pos),
      Real.exp_neg,jetPhiLog,jetExp_logPhi]
  rw [starGateArg,norm_mul,norm_pow,show ‖plusComplex τ‖ = _ from plusComplex_tau_norm,
    hb,← Real.exp_natCast_mul,← Real.exp_add]
  congr 1
  ring

theorem starGateArg_ne (j : ℕ) : starGateArg j ≠ 0 :=
  norm_pos_iff.mp ((starGateArg_norm j).symm ▸ Real.exp_pos _)

theorem starPoint_arg (r : ℕ) : starPoint r = starGateArg (r/4+1) := rfl

theorem starGateScale_succ (x : ℂ) (h : ℕ) :
    gateScale plusOrderComplex true (plusComplex τ*x) (h+1) =
      (x⁻¹)^289 * gateScale plusOrderComplex true x h := by
  have hτ : plusOrderComplex t = plusComplex τ := plusOrderComplex_t
  have hτ0 : plusComplex τ ≠ 0 := (map_ne_zero plusComplex).mpr τ_ne
  have he (i : ℕ) : jetPoint (plusComplex τ)⁻¹ (plusComplex τ*x) (i+1) =
      jetPoint (plusComplex τ)⁻¹ x i := by
    rw [jetPoint,jetPoint,pow_succ,mul_assoc,← mul_assoc ((plusComplex τ)⁻¹),
      inv_mul_cancel₀ hτ0,one_mul]
  simp only [gateScale,ite_true,hτ,he]
  rw [prod_range_succ']
  simp [jetPoint, mul_comm]

noncomputable def starFactor (x : ℂ) : Block ℂ :=
  (primitiveMatrix.map (eval₂RingHom plusOrderComplex x)).scale ((x⁻¹)^289)

noncomputable def starProduct (j : ℕ) : Block ℂ :=
  ((U true (j+2)).map (eval₂RingHom plusOrderComplex (starGateArg (j+1)))).scale
    (gateScale plusOrderComplex true (starGateArg (j+1)) (j+2))

theorem starScale_mul (M N : Block ℂ) (a b : ℂ) :
    (M.scale a).mul (N.scale b) = (M.mul N).scale (a*b) := by
  apply Block.ext_parts <;> simp only [Block.mul,Block.scale] <;> ring

theorem starProduct_succ (j : ℕ) :
    starProduct (j+1) = (starFactor (starGateArg (j+1))).mul (starProduct j) := by
  have hτ : plusOrderComplex t = plusComplex τ := plusOrderComplex_t
  have he := U_forward_eval plusOrderComplex (starGateArg (j+1)) (j+2)
  rw [hτ,← starGateArg_step] at he
  unfold starProduct starFactor
  rw [starScale_mul,he,starGateArg_step,starGateScale_succ]

theorem starProduct_zero :
    starProduct 0 = (starFactor (starGateArg 0)).mul
      (starFactor ((plusComplex τ)⁻¹*starGateArg 0)) := by
  have hτ : plusOrderComplex t = plusComplex τ := plusOrderComplex_t
  have hτ0 : plusComplex τ ≠ 0 := (map_ne_zero plusComplex).mpr τ_ne
  have hbase : plusComplex τ*((plusComplex τ)⁻¹*starGateArg 0) = starGateArg 0 := by
    rw [← mul_assoc,mul_inv_cancel₀ hτ0,one_mul]
  have he := U_forward_eval plusOrderComplex (starGateArg 0) 1
  rw [hτ,← starGateArg_step] at he
  have he' := U_forward_eval plusOrderComplex ((plusComplex τ)⁻¹*starGateArg 0) 0
  rw [hτ,hbase,U_zero,Block.map_eye,Block.mul_eye] at he'
  unfold starProduct starFactor
  rw [starScale_mul,he,he',starGateArg_step,starGateScale_succ,← hbase,starGateScale_succ,gateScale,prod_range_zero,mul_one]
  simp [hτ0]

theorem starColumn_product {n : ℕ} (i : RootIndex n) (hi : isStar i) :
    adjustedGate false i.1.val i.2 =
      (starProduct (i.1.val.2/4)).act (1,(pick i.1.val.1 i.1.val.2:ℂ)) := by
  have hm : i.1.val.1.positive = true := by rw [hi.1]; rfl
  have hh : height i.1.val.1 i.1.val.2 = i.1.val.2/4+2 := by rw [hi.1]; rfl
  change jetGateColumn plusOrderComplex i.1.val.1.positive (coordPoint i)
    (height i.1.val.1 i.1.val.2) (pick i.1.val.1 i.1.val.2) = _
  rw [hm,hh,hi.2,starPoint_arg]
  unfold jetGateColumn starProduct
  rw [Block.act_scale]
  apply congrArg (fun u : ℂ × ℂ => gateScale plusOrderComplex true (starGateArg (i.1.val.2/4+1))
    (i.1.val.2/4+2) • u)
  simp [chooseColumn,Block.act,mul_comm]

theorem starRadius {n : ℕ} (i : RootIndex n) (hi : isStar i) :
    radial i = 2*(i.1.val.2/4:ℕ)+1 := by
  have hr := rootAllowed i
  rw [hi.1] at hr
  have hmod : i.1.val.2 % 4 = 2 := hr.2
  have h : i.1.val.2 = 4*(i.1.val.2/4)+2 := by omega
  have h' := congrArg (fun r : ℕ => (r:ℝ)) h
  unfold radial radius
  rw [hi.1]
  push_cast at h' ⊢
  change (i.1.val.2:ℝ)/2 = 2*((i.1.val.2/4:ℕ):ℝ)+1
  linarith

end FibFrame.Gates
