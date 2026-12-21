module

public import MirrorMatrix
public import JetGateColumn

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin
namespace FibFrame.Gates
open Packed

variable {K : Type*} [NormedField K]

theorem eval_conjugate (f : GoldenField →+* K) (x : K) :
    eval₂RingHom (f.comp conjugate) x = (eval₂RingHom f x).comp conjugatePoly := by
  apply RingHom.ext
  intro p
  exact (eval₂_map conjugate f x (p:=p)).symm

def normalizedStep (f : GoldenField →+* K) (x : K) :=
  (T.map (eval₂RingHom f x)).scale (x⁻¹^289)

theorem normalize_mirror (f : GoldenField →+* K) {x : K} (hx : x ≠ 0) :
    normalizedStep (f.comp conjugate) x⁻¹ = (normalizedStep f x).scale (f mirrorRatio) := by
  rw [normalizedStep,eval_conjugate,← Block.map_map,mirror_matrix',Block.map_scale,
    normalizedStep,← reverseT_eval₂ f x hx,Block.scale_scale,Block.scale_scale,Block.scale_scale]
  rw [coe_eval₂RingHom,eval₂_C,inv_inv,inv_pow,
    show x^578 = x^289*x^289 by rw [← pow_add]]
  simp only [mul_assoc]
  rw [← mul_assoc (x^289)⁻¹,inv_mul_cancel₀ (pow_ne_zero _ hx),
    one_mul,mul_comm]

def stepPoint (f : O →+* K) (pos : Bool) (x : K) (i : ℕ) : K :=
  if pos then jetPoint (f t)⁻¹ x (i+1) else jetPoint (f t) x i

theorem point_mirror (f : GoldenField →+* K) (pos : Bool) (x : K) (i : ℕ) :
    stepPoint ((f.comp conjugate).comp goldenOrderIncl) pos x⁻¹ i =
      (stepPoint (f.comp goldenOrderIncl) pos x i)⁻¹ := by
  cases pos <;> simp [stepPoint,jetPoint,incl_t,conj_τ,inv_pow,mul_comm]

theorem point_step_ne (f : GoldenField →+* K) (pos : Bool) {x : K} (hx : x ≠ 0) (i : ℕ) :
    stepPoint (f.comp goldenOrderIncl) pos x i ≠ 0 := by
  have ht : (f.comp goldenOrderIncl) t ≠ 0 := by
    rw [RingHom.comp_apply,incl_t]
    exact (map_ne_zero_iff _ f.injective).mpr τ_ne
  cases pos
  · exact mul_ne_zero (pow_ne_zero _ ht) hx
  · exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ht)) hx

theorem eval_link (M : Block O[X]) (f : O →+* K) (pos : Bool) (x : K) (i : ℕ) :
    (link M pos i).map (eval₂RingHom f x) =
      let P := M.map (eval₂RingHom f (stepPoint f pos x i))
      if pos then P else P.adj := by
  have he (k : O) : (eval₂RingHom f x).comp (compRingHom (C k*X)) =
      eval₂RingHom f (f k*x) := by
    apply Polynomial.ringHom_ext <;> simp
  have hq : f q = (f t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,show q*t=1 by rw [mul_comm];exact q_inverse,map_one]
  cases pos <;> simp only [link,Bool.false_eq_true,ite_false,ite_true,Block.map_adj,
    Block.map_map,he,stepPoint,jetPoint] <;> rw [map_pow f] 
  rw [hq]

end FibFrame.Gates
