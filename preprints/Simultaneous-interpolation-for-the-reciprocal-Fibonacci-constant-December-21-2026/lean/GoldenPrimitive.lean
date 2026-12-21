module

public import PrimitiveIdentity
public import TransportRank
public import ThinGoldenLiouville
public import Spacing

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureScout Thin Polynomial Filter

namespace FibFrame.Packed

abbrev inclPoly : O[X] →+* GoldenField[X] := Polynomial.mapRingHom goldenOrderIncl
def T : Block GoldenField[X] := primitiveMatrix.map inclPoly
def rawT : Block GoldenField[X] := raw.poly.map inclPoly

theorem incl_alpha : goldenOrderIncl alpha = goldenAlpha :=
  QuadraticAlgebra.mapRingHom_omega (Int.castRingHom ℚ) (1:ℤ) (1:ℤ)

theorem incl_beta : goldenOrderIncl beta = 1-goldenAlpha := by
  rw [beta,map_sub,map_one,incl_alpha]

theorem incl_q : goldenOrderIncl q = (tau goldenAlpha)⁻¹ := by
  rw [q,map_neg,map_pow,incl_beta]
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [tau,neg_mul_neg,← mul_pow,pair_mul goldenAlpha_sq]
  norm_num

theorem eval_incl (p : O[X]) (x : GoldenField) :
    evalRingHom x (inclPoly p) = eval₂RingHom goldenOrderIncl x p :=
  eval_map goldenOrderIncl x

theorem eval_block (M : Block O[X]) (x : GoldenField) :
    (M.map inclPoly).map (evalRingHom x) = M.map (eval₂RingHom goldenOrderIncl x) := by
  apply Block.ext_parts <;> simp only [Block.map,eval_incl]

theorem chart_spec {K : Type*} [Field K] [CharZero K] (r : O →+* K)
    {a x : K} (ha : a^2=a+1) (hr : r alpha = a) (hx : x ≠ 0) :
    Specializes r x (delta a) (chart a x) := by
  have hb : r beta = 1-a := by rw [beta,map_sub,map_one,hr]
  have hi (i : ℕ) : x^i * x⁻¹^i = 1 := by rw [← mul_pow,mul_inv_cancel₀ hx,one_pow]
  constructor
  · intro i j
    simp only [chart,hr,hb,pow_add]
    rw [mul_assoc, mul_div_cancel₀ _ (delta_ne ha),mul_sub,
      mul_left_comm (x^i) ((1-a)^j),hi]
    ring
  · intro i j
    simp only [chart,hr,hb,pow_add]
    rw [mul_add,mul_left_comm (x^i) ((1-a)^j),hi]
    ring

theorem represents_rawT : represents rawT 309 (5^8) := by
  intro z hz
  rw [rawT,eval_block,← Four.run_eq,(chart_spec goldenOrderIncl goldenAlpha_sq incl_alpha hz).run_raw,
    show delta goldenAlpha ^ 16 = (5:GoldenField)^8 by
      rw [show 16=2*8 by decide,pow_mul,delta_sq goldenAlpha_sq]]
  push_cast
  rfl

theorem rawT_factor : rawT = T.scale (inclPoly scalar.poly) := by
  rw [rawT,primitive_identity,Block.map_scale,T]

theorem scaled_row_det {K : Type*} [Field K]
    (M : Block K[X]) (c : K) (s : K[X]) (A : K[X] × K[X]) :
    rowDet A (transferRow c (M.scale s).a (M.scale s).b (M.scale s).c (M.scale s).d A) =
      s * rowDet A (transferRow c M.a M.b M.c M.d A) := by
  simp only [rowDet,transferRow,Block.scale]
  ring

theorem rank_T (hξ₀ : xi ∉ Set.range goldenEmbPlus) (hξ₁ : xi ∉ Set.range goldenEmbMinus)
    {A : GoldenField[X] × GoldenField[X]} (hA : A ≠ 0) :
    rowDet A (transferRow (tau goldenAlpha) T.a T.b T.c T.d A) ≠ 0 := by
  have h := rank_of_transport (by norm_num : (5:ℚ)^8 ≠ 0) represents_rawT hξ₀ hξ₁ hA
  rw [rawT_factor,scaled_row_det] at h
  exact right_ne_zero_of_mul h

open FibonacciSpacing in
theorem rank_exceptional {w : ℝ} (hw : 2 < w) (hex : Exceptional sumFib w)
    {A : GoldenField[X] × GoldenField[X]} (hA : A ≠ 0) :
    rowDet A (transferRow (tau goldenAlpha) T.a T.b T.c T.d A) ≠ 0 := by
  have hi : Irrational xi := by rw [xi_series]; exact ReciprocalDensity.exponent_bound.1
  have he : ∀ V : ℕ, ∃ (u : ℤ) (v : ℕ), V ≤ v ∧ 0 < v ∧
      |xi - (u:ℝ)/(v:ℝ)| < (v:ℝ)^(-w) := by
    intro V
    obtain ⟨v,hv,u,_,ha⟩ := frequently_atTop.mp hex (max V 1)
    exact ⟨u,v,(le_max_left _ _).trans hv, (le_max_right _ _).trans hv,by rw [xi_series];exact ha⟩
  obtain ⟨h₀,h₁⟩ := golden_not_mem_of_exceptional hi hw he
  exact rank_T h₀ h₁ hA

end FibFrame.Packed
