module

public import IndexPrimitiveProduct
public import Mathlib.Algebra.DualNumber

@[expose] public section

namespace FibFrame

open TrivSqZeroExt
open scoped DualNumber
variable {R : Type*} [CommRing R]

def indexDualReduction : R[ε] →+* R := (fstHom R R R).toRingHom

/-- Two vanishing blocks in the same path force both the value and the
first-order coefficient of the full path to vanish. -/
theorem indexDual_two_zeros (U V W : Block R[ε])
    (hU : U.map indexDualReduction = indexZeroBlock)
    (hW : W.map indexDualReduction = indexZeroBlock) :
    (U.mul V).mul W = indexZeroBlock := by
  have hUa : fst U.a = 0 := congrArg Block.a hU
  have hUb : fst U.b = 0 := congrArg Block.b hU
  have hUc : fst U.c = 0 := congrArg Block.c hU
  have hUd : fst U.d = 0 := congrArg Block.d hU
  have hWa : fst W.a = 0 := congrArg Block.a hW
  have hWb : fst W.b = 0 := congrArg Block.b hW
  have hWc : fst W.c = 0 := congrArg Block.c hW
  have hWd : fst W.d = 0 := congrArg Block.d hW
  apply Block.ext_parts <;> apply TrivSqZeroExt.ext <;>
    simp [Block.mul,indexZeroBlock,hUa,hUb,hUc,hUd,hWa,hWb,hWc,hWd]

/-- The first-order coefficient cancels a simple vanishing normalization,
without taking a derivative in a field or dividing in a residue ring. -/
theorem indexDual_simple_normalization (T U V W : Block R[ε]) (s : R[ε])
    (h₀ : fst s = 0) (h₁ : IsUnit (snd s))
    (hU : U.map indexDualReduction = indexZeroBlock)
    (hW : W.map indexDualReduction = indexZeroBlock)
    (he : T.scale s = (U.mul V).mul W) :
    T.map indexDualReduction = indexZeroBlock := by
  rw [indexDual_two_zeros U V W hU hW] at he
  have H : (T.map indexDualReduction).scale (snd s) = indexZeroBlock := by
    apply Block.ext_parts
    · have h := congrArg (fun M => snd (Block.a M)) he
      simpa [Block.scale,Block.map,indexDualReduction,indexZeroBlock,DualNumber.snd_mul,h₀] using h
    · have h := congrArg (fun M => snd (Block.b M)) he
      simpa [Block.scale,Block.map,indexDualReduction,indexZeroBlock,DualNumber.snd_mul,h₀] using h
    · have h := congrArg (fun M => snd (Block.c M)) he
      simpa [Block.scale,Block.map,indexDualReduction,indexZeroBlock,DualNumber.snd_mul,h₀] using h
    · have h := congrArg (fun M => snd (Block.d M)) he
      simpa [Block.scale,Block.map,indexDualReduction,indexZeroBlock,DualNumber.snd_mul,h₀] using h
  exact (indexBlock_scale_zero_iff _ _ h₁).mp H

end FibFrame
