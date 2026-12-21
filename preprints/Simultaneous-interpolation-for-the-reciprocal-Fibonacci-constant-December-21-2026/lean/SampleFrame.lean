module

public import SampleStride

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset Matrix MeasureScout Thin FibFrame
open FibFrame.Packed (O)

def pathBlock (m : ℕ) : ℕ → Block O
  | 0 => Block.eye
  | h+1 => (stepBlock (m+2*h)).mul (pathBlock m h)

def pathLeft (m h : ℕ) : O := ∏ j ∈ range h, scaleLeft (m+2*j)
def pathRight (m h : ℕ) : O := ∏ j ∈ range h, scaleRight (m+2*j)

theorem path_stride (m h : ℕ) (hm : 2 ∣ m) (u v : ℚ) :
    goldenOrderIncl (pathRight m h) •
      ((pathBlock m h).map goldenOrderIncl).act (column GoldenField m u v) =
    goldenOrderIncl (pathLeft m h) • column GoldenField (m+2*h) u v := by
  induction h with
  | zero => simp [pathBlock,pathRight,pathLeft]
  | succ h ih =>
    have hm' : 2 ∣ m+2*h := dvd_add hm ⟨h,rfl⟩
    have hs := primitive_stride (m+2*h) hm' u v
    simp only [pathBlock,pathLeft,pathRight,prod_range_succ,map_mul,Block.map_mul,Block.act_mul]
    change (goldenOrderIncl (pathRight m h)*_) • _ =
      (goldenOrderIncl (pathLeft m h)*_) • _
    rw [mul_comm (goldenOrderIncl (pathRight m h)),← smul_smul,← Block.act_smul,ih,Block.act_smul,
      smul_comm (goldenOrderIncl (scaleRight (m+2*h))),hs,smul_smul]
    congr 2

def Z (m : ℕ) (hm : 2 ∣ m) (u v : ℤ) : O × O :=
  ((Classical.choose (clears_row (i:=0) hm (by omega) u v):ℤ),
   (Classical.choose (clears_row (i:=1) hm (by omega) u v):ℤ))

theorem Z_incl (m : ℕ) (hm : 2 ∣ m) (u v : ℤ) :
    Prod.map goldenOrderIncl goldenOrderIncl (Z m hm u v) =
      (multiplier m:GoldenField) • column GoldenField m u v := by
  have h0 := congrArg (Rat.castHom GoldenField)
    (Classical.choose_spec (clears_row (i:=0) hm (by omega) u v))
  have h1 := congrArg (Rat.castHom GoldenField)
    (Classical.choose_spec (clears_row (i:=1) hm (by omega) u v))
  apply Prod.ext
  · simpa [Z,column,stage,add_zero] using h0.symm
  · simpa [Z,column,stage,add_zero] using h1.symm

theorem Z_stride (m h : ℕ) (hm : 2 ∣ m) (hm' : 2 ∣ m+2*h) (u v : ℤ) :
    (pathRight m h * (multiplier (m+2*h):O)) • (pathBlock m h).act (Z m hm u v) =
    (pathLeft m h * (multiplier m:O)) • Z (m+2*h) hm' u v := by
  have he := path_stride m h hm (u:ℚ) (v:ℚ)
  have hi : Function.Injective (Prod.map goldenOrderIncl goldenOrderIncl) :=
    Prod.map_injective.mpr ⟨FibFrame.Packed.incl_injective,FibFrame.Packed.incl_injective⟩
  apply hi
  simp only [Block.map_smul,Block.map_act,Z_incl,Block.act_smul,smul_smul,map_mul,map_natCast]
  have he' := congrArg (fun z : GoldenField × GoldenField =>
    ((multiplier m:GoldenField)*(multiplier (m+2*h):GoldenField)) • z) he
  simpa only [smul_smul,mul_comm,mul_left_comm,mul_assoc] using he'

theorem mat_act {R : Type*} [CommRing R] (M : Block R) (v : R × R) :
    M.mat.mulVec ![v.1,v.2] = ![(M.act v).1,(M.act v).2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Block.mat,Block.act]

theorem Z_stride_mat (m h : ℕ) (hm : 2 ∣ m) (hm' : 2 ∣ m+2*h) (u v : ℤ) :
    (pathRight m h * (multiplier (m+2*h):O)) •
      (pathBlock m h).mat.mulVec ![(Z m hm u v).1,(Z m hm u v).2] =
    (pathLeft m h * (multiplier m:O)) • ![(Z (m+2*h) hm' u v).1,(Z (m+2*h) hm' u v).2] := by
  rw [mat_act]
  have H := Z_stride m h hm hm' u v
  have h0 := congrArg Prod.fst H
  have h1 := congrArg Prod.snd H
  funext i
  fin_cases i
  · exact h0
  · exact h1

end FibonacciSample
