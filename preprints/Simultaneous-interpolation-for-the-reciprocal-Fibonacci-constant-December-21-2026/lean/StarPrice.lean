module

public import Points

@[expose] public section

open Polynomial FibonacciMass Thin
open scoped goldenRatio

namespace FibFrame.Gates
open Packed

noncomputable def starPoint (r : ℕ) : ℂ :=
  plusComplex τ^(r/4+1)*plusOrderComplex Packed.beta

def isStar {n : ℕ} (i : RootIndex n) : Prop :=
  i.1.val.1 = .twoPos ∧ coordPoint i = starPoint i.1.val.2

theorem starPoint_real_formula (r : ℕ) :
    starPoint r = plusComplex τ^(r/4+1)*(-(φ⁻¹:ℝ):ℂ) := by
  unfold starPoint
  congr 1
  change plusComplex (goldenOrderIncl Packed.beta) = _
  rw [incl_beta]
  change ((goldenEmbPlus (1-goldenAlpha):ℝ):ℂ) = _
  rw [map_sub, map_one, goldenEmbPlus_alpha]
  rw [← Complex.ofReal_neg]
  apply congrArg Complex.ofReal
  apply (mul_right_cancel₀ Real.goldenRatio_pos.ne')
  rw [neg_mul,inv_mul_cancel₀ Real.goldenRatio_pos.ne',sub_mul,one_mul,← pow_two,Real.goldenRatio_sq]
  ring

theorem starPoint_square {r : ℕ} (hr : allowed .twoPos r) :
    starPoint r ^ 2 = -(plusComplex τ ^ (r/2)) := by
  have hk : 2*(r/4)+1 = r/2 := by
    have h : r % 4 = 2 := hr.2
    omega
  have hbase : (1-goldenAlpha)^2*τ = -1 := by
    have h1 : (1-goldenAlpha)*goldenAlpha = -1 := by
      linear_combination -goldenAlpha_sq
    unfold τ tau
    rw [mul_neg,← mul_pow,h1]
    norm_num
  have h : plusOrderComplex Packed.beta ^ 2 * plusComplex τ = -1 := by
    have h' := congrArg plusComplex hbase
    simpa only [map_mul,map_pow,map_neg,map_one,plusOrderComplex,RingHom.comp_apply,incl_beta] using h'
  rw [starPoint,mul_pow,← pow_mul]
  rw [show (r/4+1)*2=r/2+1 by omega,pow_succ,mul_assoc,mul_comm (plusComplex τ),h,mul_neg,mul_one]

theorem starPoint_isRoot {r : ℕ} (hr : allowed .twoPos r) :
    (G .twoPos r).eval₂ plusComplex (starPoint r) = 0 := by
  change ((poly .twoPos r).map goldenOrderIncl).eval₂ plusComplex (starPoint r) = 0
  rw [eval₂_map,eval_poly]
  have hs : step .twoPos r = 2 := by simp [step,divisor,cut,split,Mode.slope]
  have hd : divisor .twoPos r = 2 := by simp [divisor,cut,split,Mode.slope]
  have hc : cut .twoPos r = false := by simp [cut,Mode.slope]
  have he : plusOrderComplex (coeff .twoPos r) = -(plusComplex τ ^ (r/2)) := by
    change plusComplex (goldenOrderIncl (coeff .twoPos r)) = _
    unfold coeff
    rw [hd,show minus .twoPos r = true by rfl,signed,ite_eq_left rfl,map_neg,map_pow,incl_root]
    simp [Mode.positive]
  rw [hc,ite_eq_right Bool.false_ne_true,hs,show (plusComplex.comp goldenOrderIncl) = plusOrderComplex by rfl,
    he,starPoint_square hr,sub_self]

theorem starPoint_unique {r : ℕ} (hr : allowed .twoPos r) :
    ∃! j : Fiber (.twoPos,r), point (.twoPos,r) j = starPoint r := by
  have hm : starPoint r ∈ pointSet (.twoPos,r) := by
    rw [pointSet, Multiset.mem_toFinset]
    rw [mem_roots ((G_monic _ _).map _).ne_zero,IsRoot,eval_map]
    exact starPoint_isRoot hr
  let j := (pointEquiv (.twoPos,r)).symm ⟨starPoint r,hm⟩
  have hj : point (.twoPos,r) j = starPoint r :=
    congrArg Subtype.val ((pointEquiv (.twoPos,r)).apply_symm_apply ⟨starPoint r,hm⟩)
  exact ⟨j,hj,fun k hk => point_inj _ (hk.trans hj.symm)⟩

theorem starPoint_turn {r : ℕ} (hr : allowed .twoPos r) :
    turn .twoPos r = r/4+1 := by
  have h : r % 4 = 2 := hr.2
  norm_num [turn,index,start,Mode.positive,Mode.slope]; omega

noncomputable def starPrice {n : ℕ} (i : RootIndex n) : ℝ :=
  open Classical in if isStar i then 389*(radial i)^2/4 else 0

end FibFrame.Gates
