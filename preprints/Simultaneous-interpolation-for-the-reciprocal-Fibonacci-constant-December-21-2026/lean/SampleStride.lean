module

public import GoldenPrimitive
public import SampleUnitTests
public import BothRows
public import IntegralPivot

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset Matrix Polynomial MeasureScout Thin FibFrame
open FibFrame.Packed (O incl_alpha incl_q chart_spec)

def pointO (m : ℕ) : O := (evenPoint ℤ m : (Golden ℤ)ˣ)

theorem ratioO_val (R : Type*) [CommRing R] : (ratioU R : Golden R) = -(beta R)^2 := by
  simp [ratioU,div_eq_mul_inv,Units.val_mul,alphaU,betaU,pow_two]

theorem pointO_incl (m : ℕ) : goldenOrderIncl (pointO m) = point goldenAlpha m := by
  have hq : (ratioU ℤ:Golden ℤ) = FibFrame.Packed.q := ratioO_val ℤ
  have ht : (↑((ratioU ℤ)⁻¹) : Golden ℤ) = -(FibFrame.Packed.alpha^2) := by
    simp [ratioU, div_eq_mul_inv, Units.val_mul, alphaU,betaU,pow_two,alpha,
      FibFrame.Packed.alpha]
  unfold pointO evenPoint point
  rw [Units.val_pow_eq_pow_val,ht,map_pow,map_neg,map_pow,incl_alpha]
  rfl

theorem pointO_mod (p e m : ℕ) :
    reduce p e (pointO m) = (evenPoint (ZMod (p^e)) m : ModGolden p e) := by
  have ht (R : Type) [CommRing R] :
      (↑((ratioU R)⁻¹) : Golden R) = -(alpha R)^2 := by
    simp [ratioU,div_eq_mul_inv,Units.val_mul,alphaU,betaU,pow_two]
  unfold pointO evenPoint
  simp only [Units.val_pow_eq_pow_val,map_pow]
  have hZ := ht ℤ
  have hR := ht (ZMod (p^e))
  rw [hZ,hR,map_neg,map_pow]
  have ha : reduce p e (alpha ℤ) = alpha (ZMod (p^e)) := by
    apply QuadraticAlgebra.ext <;> norm_num [reduce,alpha]
  rw [ha]

def evalAt (m : ℕ) : O[X] →+* O := evalRingHom (pointO m)
def stepBlock (m : ℕ) : Block O := FibFrame.Packed.primitiveMatrix.map (evalAt m)
def stepMat (m : ℕ) : Matrix (Fin 2) (Fin 2) O := (stepBlock m).mat

theorem evalAt_incl (m : ℕ) (P : O[X]) :
    goldenOrderIncl (evalAt m P) = eval₂ goldenOrderIncl (point goldenAlpha m) P := by
  unfold evalAt
  rw [← pointO_incl]
  exact (eval₂_at_apply (p:=P) goldenOrderIncl (pointO m)).symm

def Oorbit (m : ℕ) : Values O :=
  ⟨fun i j => (-1:O)^(i*(m/2))*(Nat.fib (i*m+j):O),
   fun i j => (-1:O)^(i*(m/2))*(2*(Nat.fib (i*m+j+1):O)-(Nat.fib (i*m+j):O))⟩

theorem Oorbit_incl (m : ℕ) :
    (Oorbit m).map goldenOrderIncl = (orbit m).map (Rat.castHom _) := by
  unfold Oorbit orbit Values.map
  congr 1
  all_goals
    funext i j
    simp [e,F,luc,map_ofNat]

def scaleLeft (m : ℕ) : O :=
  (pointO m)^295*(5:O)^7*(Oorbit m).bigP

def scaleRight (m : ℕ) : O :=
  (Oorbit m).bigC * evalAt m FibFrame.Packed.common.poly

theorem bigC_eq_den_extra {R : Type*} [CommRing R] (w : Values R) :
    w.bigC = w.denProd 12*w.extra := by
  unfold Values.bigC Values.extra
  change w.fib 7 14*(w.fib 7 13*w.denProd 12) = _
  ring

theorem common_eval (m : ℕ) :
    evalAt m FibFrame.Packed.common.poly =
      ((pointO m)^4-FibFrame.Packed.q)*((pointO m)^4-FibFrame.Packed.q^3)*
        ((pointO m)^2+FibFrame.Packed.q)*((pointO m)^2+FibFrame.Packed.q^2) := by
  simp [evalAt,FibFrame.Packed.common]

theorem primitive_stride (m : ℕ) (hm : 2 ∣ m) (u v : ℚ) :
    goldenOrderIncl (scaleRight m) •
      ((stepBlock m).map goldenOrderIncl).act (column GoldenField m u v) =
    goldenOrderIncl (scaleLeft m) • column GoldenField (m+2) u v := by
  let x := point goldenAlpha m
  let w := chart goldenAlpha x
  have hs := (chart_spec goldenOrderIncl goldenAlpha_sq incl_alpha (point_ne goldenAlpha_sq m)).primitive_eval
  change w.transfer.scale (x^309 * FibFrame.delta goldenAlpha^16) =
    (FibFrame.Packed.primitiveMatrix.map (eval₂RingHom goldenOrderIncl x)).scale _ at hs
  have hM :
      (stepBlock m).map goldenOrderIncl =
        FibFrame.Packed.primitiveMatrix.map (eval₂RingHom goldenOrderIncl x) := by
    apply Block.ext_parts <;> simp [stepBlock,Block.map,evalAt_incl,x]
  have hw : w = (Oorbit m).map goldenOrderIncl := by
    rw [Oorbit_incl,← chart_orbit goldenAlpha_sq m hm]
  have hDen : (((orbit m).denProd 12:ℚ):GoldenField) ≠ 0 := by exact_mod_cast den_ne m 12
  have he : w.denProd 12 ≠ 0 := by
    rw [show w = (orbit m).map (Rat.castHom GoldenField) from chart_orbit goldenAlpha_sq m hm,
      ← Values.map_den]
    exact hDen
  have hmul : (w.transfer.scale (x^309 * FibFrame.delta goldenAlpha^16)).act
      (column GoldenField m u v) =
    (x^309 * FibFrame.delta goldenAlpha^16 * (ratio m : GoldenField)) •
      column GoldenField (m+2) u v := by
    rw [Block.act_scale,chart_stride goldenAlpha_sq m hm,smul_smul]
  rw [hs,← hM,Block.act_scale] at hmul
  have hp : FibFrame.delta goldenAlpha ≠ 0 := FibFrame.delta_ne goldenAlpha_sq
  have hx : x ≠ 0 := point_ne goldenAlpha_sq m
  have heq : (ratio m:GoldenField) * w.denProd 12 = w.bigP := by
    rw [show w = (orbit m).map (Rat.castHom GoldenField) from chart_orbit goldenAlpha_sq m hm,
      ← Values.map_den, ← Values.map_P]
    unfold ratio
    push_cast
    exact div_mul_cancel₀ _ hDen
  let g := goldenOrderIncl (evalAt m FibFrame.Packed.common.poly)
  have hg : g = (x^4-goldenOrderIncl FibFrame.Packed.q)*
      (x^4-(goldenOrderIncl FibFrame.Packed.q)^3)*
      (x^2+goldenOrderIncl FibFrame.Packed.q)*(x^2+(goldenOrderIncl FibFrame.Packed.q)^2) := by
    unfold g
    rw [common_eval]
    simp [pointO_incl,x]
  have hA : goldenOrderIncl (scaleLeft m) = x^295*(5:GoldenField)^7*w.bigP := by
    simp only [scaleLeft,map_mul,map_pow,pointO_incl,map_ofNat,Values.map_P,← hw,x]
  have hB : goldenOrderIncl (scaleRight m) = w.bigC*g := by
    simp only [scaleRight,map_mul,Values.map_C,← hw,g]
  rw [hA,hB]
  have hcross := congrArg (fun v : GoldenField × GoldenField => w.denProd 12 • v) hmul
  simp only [smul_smul] at hcross
  have hleft : w.denProd 12 * (x^14*FibFrame.delta goldenAlpha^2*w.extra*g) =
      (x^14*FibFrame.delta goldenAlpha^2)*(w.bigC*g) := by rw [bigC_eq_den_extra]; ring
  have hright : w.denProd 12 * (x^309 * FibFrame.delta goldenAlpha^16 * (ratio m:GoldenField)) =
      (x^14*FibFrame.delta goldenAlpha^2)*(x^295*(5:GoldenField)^7*w.bigP) := by
    have hd : FibFrame.delta goldenAlpha^2 = 5 := FibFrame.delta_sq goldenAlpha_sq
    rw [show FibFrame.delta goldenAlpha^16 = FibFrame.delta goldenAlpha^2*(5:GoldenField)^7 by
      rw [← hd,← pow_mul,← pow_add]]
    rw [show x^309 = x^14*x^295 by rw [← pow_add]]
    linear_combination x^14*x^295*(FibFrame.delta goldenAlpha^2*(5:GoldenField)^7)*heq
  apply smul_right_injective (GoldenField × GoldenField)
    (mul_ne_zero (pow_ne_zero 14 hx) (pow_ne_zero 2 hp))
  dsimp only
  rw [smul_smul,smul_smul,← hleft,← hright,hg]
  exact hcross

end FibonacciSample
