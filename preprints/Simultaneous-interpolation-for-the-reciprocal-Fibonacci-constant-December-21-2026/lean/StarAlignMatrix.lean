module

public import StarAlignData
public import JetFibonacciPrefix

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open Polynomial
open scoped goldenRatio

noncomputable section

namespace FibFrame.Packed

open Code Thin

def starAlignNumerator : O := (-beta)^8*(1+q^8)
def starAlignDenominator : O := 1-q^9

theorem starAlign_primitive_left :
    starAlignDenominator * primitiveMatrix.c.eval beta =
      starAlignNumerator * primitiveMatrix.a.eval beta := by
  have h := Code.eq (p := const starAlignDenominator * candidateC - const starAlignNumerator * candidateA)
    (q := (Code.term 1 - const beta) * starAlignLeft) (by decide +kernel)
  have h' := congrArg (Polynomial.eval beta) h
  simp only [poly_sub,poly_mul,poly_const,poly_term,pow_one,eval_sub,eval_mul,eval_C,eval_X,
    sub_self,zero_mul] at h'
  exact sub_eq_zero.mp h'

theorem starAlign_primitive_right :
    starAlignDenominator * primitiveMatrix.d.eval beta =
      starAlignNumerator * primitiveMatrix.b.eval beta := by
  have h := Code.eq (p := const starAlignDenominator * candidateD - const starAlignNumerator * candidateB)
    (q := (Code.term 1 - const beta) * starAlignRight) (by decide +kernel)
  have h' := congrArg (Polynomial.eval beta) h
  simp only [poly_sub,poly_mul,poly_const,poly_term,pow_one,eval_sub,eval_mul,eval_C,eval_X,
    sub_self,zero_mul] at h'
  exact sub_eq_zero.mp h'

end FibFrame.Packed
