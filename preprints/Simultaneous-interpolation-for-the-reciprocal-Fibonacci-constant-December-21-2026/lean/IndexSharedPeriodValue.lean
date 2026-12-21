module

public import IndexMoreValuation
public import IndexSharedPeriodGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

/-- The prior 8− gate costs at most one primary power at the later cubic. -/
theorem indexSharedSix_cofactor {p e d m r R : ℕ} (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p)
    (hr : allowed .sixNeg r) (hR : allowed .eightNeg R) (hrem : 4*r=3*R+2*d)
    (x : IndexRootRing p m d) (hx : (poly .sixNeg r).eval₂ (indexRootReduce p m d) x = 0) :
    ∃ C : IndexRootRing p m d, ∃ U : (IndexRootRing p m d)ˣ,
      (poly .eightNeg R).eval₂ (indexRootReduce p m d) x*C = (p:IndexRootRing p m d)^e*U := by
  let f := indexRootReduce p m d
  let q := f Packed.q
  let P := (p:IndexRootRing p m d)^e
  obtain ⟨U,hU⟩ := indexMore_qdiff (m:=m) h he
  have hq : IsUnit q := (rootUnit_inv .sixNeg).map f
  have hx₃ := indexParent_of_root f x hr hx
  norm_num [indexParentDegree,indexParentCoeff,Mode.slope,split,minus,signed,rootUnit,Mode.positive] at hx₃
  have hx₂₄ : x^24 = q^(2*r) := by
    rw [show (24:ℕ)=3*8 by decide,pow_mul,hx₃,← pow_mul]
    congr 1
    have h₄ := hr.2
    omega
  have h₂ : 2 ∣ R := hR.2
  have hcut : cut .eightNeg R = false := rfl
  let u := (q^(3*(R/2)))
  have hz : x^24-u = P*(u*U) := by
    rw [hx₂₄,show 2*r=3*(R/2)+d by omega,pow_add]
    change u*q^d-u = P*(u*U)
    have hh : q^d-1=P*U := hU
    linear_combination u*hh
  refine ⟨?_,⟨(hq.pow (3*(R/2))).unit*U,?_⟩⟩
  · exact if 4 ∣ R then
      (x^4)^5-(x^4)^4*(q^(R/4))+(x^4)^3*(q^(R/4))^2-
      (x^4)^2*(q^(R/4))^3+(x^4)*(q^(R/4))^4-(q^(R/4))^5
      else (x^8)^2+(x^8)*(q^(R/2))+(q^(R/2))^2
  · simp only [Units.val_mul,IsUnit.unit_spec]
    change _=P*(u*U)
    rw [← hz]
    by_cases hh : 4 ∣ R
    · rw [ite_eq_left hh]
      have hEval : (poly .eightNeg R).eval₂ f x = x^4+q^(R/4) := by
        simp only [eval_poly,hcut,Mode.slope,step,divisor,split,minus,hh,ite_true,ite_false,decide_true,
          coeff,rootUnit,Mode.positive,Bool.false_eq_true,signed,map_neg,map_pow,sub_neg_eq_add,
          Nat.reduceMul,Nat.reduceDiv]
        rfl
      rw [hEval,show x^24=(x^4)^6 by ring,show u=(q^(R/4))^6 by
        unfold u; rw [← pow_mul]; congr 1; omega]
      ring
    · rw [ite_eq_right hh]
      have hEval : (poly .eightNeg R).eval₂ f x = x^8-q^(R/2) := by
        simp only [eval_poly,hcut,Mode.slope,step,divisor,split,minus,hh,ite_false,decide_false,
          coeff,rootUnit,Mode.positive,Bool.false_eq_true,signed,map_pow,
          Nat.reduceMul,Nat.reduceDiv]
        rfl
      rw [hEval,show x^24=(x^8)^3 by ring,show u=(q^(R/2))^3 by unfold u; rw [← pow_mul]; congr 1; omega]
      ring

end FibFrame.Gates
