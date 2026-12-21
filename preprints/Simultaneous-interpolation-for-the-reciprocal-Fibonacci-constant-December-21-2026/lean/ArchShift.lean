module

public import CleanMatrix
public import ArchModel

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed
open FibonacciSpacing FibonacciPrimary
variable {n J N k : ℕ}

theorem adj_cancel (n : ℕ) :
    ‖∏ i : Row n, rowAdj false i‖ * ‖∏ i : Row n, rowAdj true i‖ = 1 := by
  rw [← norm_mul,← prod_mul_distrib]
  suffices (∏ i : Row n, rowAdj false i * rowAdj true i) = 1 by rw [this,norm_one]
  refine prod_eq_one fun i _ => ?_
  rcases i with (i|i)|i
  · exact adjusters_mul (rootAllowed i) i.2
  · exact one_mul 1
  · exact one_mul 1

theorem paired_changes (u v : ℤ) (p : Pick n) :
    (‖(evaluationMatrix n false).det‖ * ‖(evaluationMatrix n true).det‖) * pairSize (minors n u v p) =
      (‖∏ i : Row n, rowShift false i‖ * ‖∏ i : Row n, rowShift true i‖) *
        (‖baseDet n u v (pickPlace false p)‖ * ‖baseDet n u v (pickPlace true p)‖) := by
  have hd := congrArg₂ (· * ·) (place_identity false u v p) (place_identity true u v p)
  rw [mul_mul_mul_comm,adj_cancel,one_mul,mul_mul_mul_comm,
    mul_mul_mul_comm (‖∏ i : Row n, rowShift false i‖)] at hd
  simpa only [placeMap,ite_true,Bool.false_eq_true,ite_false,plusComplex,minusComplex,
    jetComplex_norm,pairSize] using hd

def reflectionLog : ℝ := Real.log ‖plusComplex mirrorRatio‖
def pathLog (i : RootIndex n) : ℝ :=
  reflectionLog*(height i.1.val.1 i.1.val.2:ℝ) + jetPhiLog*(topDeg n:ℝ)*radial i

theorem gateShift_pair (i : RootIndex n) :
    ‖gateShift false i‖ * ‖gateShift true i‖ = Real.exp (pathLog i) := by
  have hp : (Real.exp reflectionLog) = ‖plusComplex mirrorRatio‖ :=
    Real.exp_log (norm_pos_iff.mpr ((map_ne_zero_iff _ plusComplex.injective).mpr mirrorRatio_ne))
  have hr : Real.exp (reflectionLog*(height i.1.val.1 i.1.val.2:ℝ)) =
      ‖plusComplex mirrorRatio‖^height i.1.val.1 i.1.val.2 := by
    rw [mul_comm,Real.exp_natCast_mul,hp]
  rw [pathLog,Real.exp_add,hr]
  unfold gateShift
  cases hi : i.1.val.1.positive <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,norm_one,one_mul,mul_one,norm_mul,norm_pow,
      norm_inv,coordPoint,point_norm (rootAllowed i),signedRadius,hi,← Real.exp_neg,← Real.exp_natCast_mul,
      radial,mul_neg,neg_neg] <;> ring_nf

theorem sampleShift_pair (i : Grid n) :
    ‖rowShift false (.inl (.inr i) : Row n)‖ * ‖rowShift true (.inl (.inr i) : Row n)‖ =
      Real.exp (jetPhiLog*(topDeg n:ℝ)*sampleHeight i) := by
  simp only [rowShift,ite_true,ite_false,Bool.false_eq_true,norm_one,mul_one,norm_pow,
    samplePoint_norm,← Real.exp_natCast_mul,sampleHeight]
  ring_nf

theorem rowShift_norm_jet (dual : Bool) (i : AnalyticCoord (jetLength n)) :
    ‖rowShift dual (.inr i : Row n)‖ = 1 := norm_one

theorem allShift_pair (n : ℕ) :
    ‖∏ i : Row n, rowShift false i‖ * ‖∏ i : Row n, rowShift true i‖ =
      Real.exp (jetPhiLog*mainShift n +
        ∑ i : RootIndex n, reflectionLog*(height i.1.val.1 i.1.val.2:ℝ)) := by
  rw [norm_prod,norm_prod,← prod_mul_distrib,Fintype.prod_sum_type,Fintype.prod_sum_type]
  have hg : (∏ i : GateCoord n,
      ‖rowShift false (.inl (.inl i) : Row n)‖ * ‖rowShift true (.inl (.inl i) : Row n)‖) =
      Real.exp (∑ i : RootIndex n, pathLog i) := by
    rw [Real.exp_sum]
    exact prod_congr rfl (fun i _ => gateShift_pair i)
  rw [hg]
  simp only [sampleShift_pair,rowShift_norm_jet,prod_const_one,mul_one,← Real.exp_sum,
    ← Real.exp_add]
  simp only [pathLog,sum_add_distrib,← mul_sum]
  rw [band_sum (n:=n) radial]
  unfold mainShift linearMass sampleMass
  ring_nf

end FibFrame.Gates
