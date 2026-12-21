module

public import MirrorStep
public import MirrorJet
public import JetGateEval

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin
namespace FibFrame.Gates
open Packed
variable {K : Type*} [NormedField K]

def orient (pos : Bool) (M : Block K) := if pos then M else M.adj

theorem orient_scale (pos : Bool) (M : Block K) (k : K) :
    orient pos (M.scale k) = (orient pos M).scale k := by
  cases pos <;> simp [orient,Block.scale,Block.adj]

def normalizedPath (f : GoldenField →+* K) (pos : Bool) (x : K) (h : ℕ) :=
  ((U pos h).map (eval₂RingHom (f.comp goldenOrderIncl) x)).scale
    (gateScale (f.comp goldenOrderIncl) pos x h)

theorem path_zero (f : GoldenField →+* K) (pos : Bool) (x : K) :
    normalizedPath f pos x 0 = Block.eye := by simp [normalizedPath,gateScale,U_zero]

theorem path_succ (f : GoldenField →+* K) (pos : Bool) (x : K) (h : ℕ) :
    normalizedPath f pos x (h+1) =
      (normalizedPath f pos x h).mul (orient pos
        (normalizedStep f (stepPoint (f.comp goldenOrderIncl) pos x h))) := by
  rw [normalizedPath,U_step,Block.map_mul,hop,eval_link,normalizedStep,orient_scale,
    normalizedPath,Block.scale_mul,← gate_eval_from_field]
  rw [gateScale,Finset.prod_range_succ]
  rfl

theorem path_mirror (f : GoldenField →+* K) (pos : Bool) {x : K} (hx : x ≠ 0) (h : ℕ) :
    normalizedPath (f.comp conjugate) pos x⁻¹ h =
      (normalizedPath f pos x h).scale (f mirrorRatio ^ h) := by
  induction h with
  | zero => rw [path_zero,path_zero,pow_zero,Block.scale_one]
  | succ h ih =>
    rw [path_succ,path_succ,ih,point_mirror,normalize_mirror f (point_step_ne f pos hx h),
      orient_scale,Block.scale_mul,pow_succ]

theorem choose_scale (M : Block K) (k : K) (j : ℕ) :
    chooseColumn (M.scale k) j = k • chooseColumn M j := by
  apply Prod.ext <;> simp [chooseColumn,Block.scale] <;> ring

theorem normalized_choose (f : GoldenField →+* K) (pos : Bool) (x : K) (h j : ℕ) :
    jetGateColumn (f.comp goldenOrderIncl) pos x h j =
      chooseColumn (normalizedPath f pos x h) j := by
  rw [normalizedPath,choose_scale];rfl

theorem mirror_column (f : GoldenField →+* K) (pos : Bool) {x : K} (hx : x ≠ 0) (h j : ℕ) :
    jetGateColumn ((f.comp conjugate).comp goldenOrderIncl) pos x⁻¹ h j =
      (f mirrorRatio^h) • jetGateColumn (f.comp goldenOrderIncl) pos x h j := by
  rw [normalized_choose,normalized_choose,path_mirror f pos hx,choose_scale]

theorem mirror_scale (f : GoldenField →+* K) (pos : Bool) (x : K) (h : ℕ) :
    gateScale ((f.comp conjugate).comp goldenOrderIncl) pos x⁻¹ h =
      (gateScale (f.comp goldenOrderIncl) pos x h)⁻¹ := by
  change (∏ i ∈ Finset.range h, (stepPoint ((f.comp conjugate).comp goldenOrderIncl) pos x⁻¹ i)⁻¹^289) =
    (∏ i ∈ Finset.range h, (stepPoint (f.comp goldenOrderIncl) pos x i)⁻¹^289)⁻¹
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [point_mirror,inv_pow]

theorem scale_ne (f : GoldenField →+* K) (pos : Bool) {x : K} (hx : x ≠ 0) (h : ℕ) :
    gateScale (f.comp goldenOrderIncl) pos x h ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ =>
    pow_ne_zero 289 (inv_ne_zero (point_step_ne f pos hx i)))

abbrev minusComplex : GoldenField →+* ℂ := jetComplex goldenEmbMinus
theorem complex_comp : plusComplex.comp conjugate = minusComplex := by
  apply RingHom.ext
  intro z
  exact congrArg Complex.ofReal (plus_conjugate z)

end FibFrame.Gates
