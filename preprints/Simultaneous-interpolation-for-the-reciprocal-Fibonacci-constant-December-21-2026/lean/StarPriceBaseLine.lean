module

public import StarPriceTransfer
public import StarAlignMatrix
public import StarAlignValues

@[expose] public section

open Polynomial Thin
open scoped goldenRatio

namespace FibFrame.Gates

open Packed

theorem starOrder_q : plusOrderComplex Packed.q = (plusComplex τ)⁻¹ := by
  change plusComplex (goldenOrderIncl Packed.q) = _
  rw [incl_q, map_inv₀]
  rfl

theorem starQ_eq_inv : starQ = (plusComplex τ)⁻¹ := by
  have h := starArg_eq 1
  rw [pow_one] at h
  rw [← h,plusArg]
  change plusComplex ((goldenX 1)⁻¹) = _
  rw [map_inv₀,goldenX,pow_one]
  rfl

theorem starOrder_beta : plusOrderComplex Packed.beta = -starX := by
  have hh := starPoint_real_formula 0
  change (plusComplex τ)^1*plusOrderComplex Packed.beta = (plusComplex τ)^1*(-(φ⁻¹:ℝ):ℂ) at hh
  exact mul_left_cancel₀ (pow_ne_zero 1 ((map_ne_zero plusComplex).mpr τ_ne)) hh

theorem starGateY_zero : starGateY 0 = starX := by
  have he : plusComplex τ = -((φ:ℝ):ℂ)^2 := by
    rw [τ,tau,map_neg,map_pow]
    change -((goldenEmbPlus goldenAlpha:ℝ):ℂ)^2 = _
    rw [goldenEmbPlus_alpha]
  rw [starGateY,starGateArg,pow_one,he,starOrder_beta,starX,Complex.ofReal_inv]
  have hp : ((φ:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenRatio_pos.ne'
  field_simp

theorem starGateY_step (j : ℕ) : starGateY (j+1) = starQ*starGateY j := by
  rw [starGateY,starGateArg_step,mul_inv_rev,starQ_eq_inv,starGateY,mul_comm]

theorem starInitial_of_base_value (w : ℕ → ℂ)
    (h : w 0 = starX^8*(1+starQ^8)/(1-starQ^9)) : StarInitial w := by
  have hq : starQ^9 ≠ 1 := by
    intro he
    have hn : ‖starQ^9‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (starQ_le.trans_lt (by norm_num)) (by decide)
    rw [he,norm_one] at hn
    exact (lt_irrefl _) hn
  have hne : 1-starQ^9 ≠ 0 := sub_ne_zero.mpr hq.symm
  have map_align (p q₀ : Packed.O[X])
      (H : (1-Packed.q^9)*p.eval Packed.beta = (-Packed.beta)^8*(1+Packed.q^8)*q₀.eval Packed.beta) :
      p.eval₂ plusOrderComplex (starGateArg 0) = w 0*q₀.eval₂ plusOrderComplex (starGateArg 0) := by
    have H' := congrArg plusOrderComplex H
    simp only [map_mul,map_sub,map_one,map_pow,map_neg,map_add,starOrder_q,← starQ_eq_inv,
      starOrder_beta,neg_neg] at H'
    rw [h,div_mul_eq_mul_div,eq_div_iff hne]
    simp only [starGateArg,pow_zero,one_mul,eval₂_hom]
    exact (mul_comm ..).trans H'
  have hleft := map_align primitiveMatrix.c primitiveMatrix.a starAlign_primitive_left
  have hright := map_align primitiveMatrix.d primitiveMatrix.b starAlign_primitive_right
  intro v
  simp only [starFactor,Block.act,Block.scale,Block.map,coe_eval₂RingHom,hleft,hright]
  ring

end FibFrame.Gates
