module

public import IndexMoreValuation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

/-- The eighth-slope gate at d/4 costs a primary power at the cubic at 2d/3. -/
theorem indexDeepSix_cofactor {p e d r R : ℕ} (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p)
    (hr : allowed .sixNeg r) (hR : allowed .eightNeg R) (hrem : 4*r=3*R+10*d)
    (x : IndexMoreRing p e d) (hx : (poly .sixNeg r).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0) :
    ∃ C : IndexMoreRing p e d, ∃ U : (IndexMoreRing p e d)ˣ,
      (poly .eightNeg R).eval₂ (indexRootReduce p (2*(2*e)) d) x*C = (p:IndexMoreRing p e d)^e*U := by
  let f := indexRootReduce p (2*(2*e)) d
  let q := f Packed.q
  let P := (p:IndexMoreRing p e d)^e
  obtain ⟨U,hU⟩ := indexMore_qdiff (m:=2*(2*e)) h he
  let G := (q^d)^4+(q^d)^3+(q^d)^2+q^d+1
  have hsmall : (indexRootReduce p e d Packed.q)^d=1 := by
    rw [h.z_coeff,← pow_mul,Nat.mul_comm 2 d,pow_mul]
    have hZ : (indexRootZ p e d : IndexRootRing p e d)^d = -1 := by
      simpa only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one] using congrArg Units.val h.z_neg
    rw [hZ,neg_sq,one_pow]
  have hG : IsUnit G := by
    apply indexMoreOne_unit
    have hq0 : indexMoreOne p e d q = indexRootReduce p e d Packed.q :=
      indexMoreReduce_coeff _ _ _ _ _ _
    simp only [G,map_add,map_pow,map_one,hq0,hsmall,one_pow]
    convert indexRoot_map_unit h (RingHom.id _) h.prime_five using 1; norm_num
  have hVal : q^(5*d)-1 = (p:IndexMoreRing p e d)^e*(U*hG.unit : (IndexMoreRing p e d)ˣ).val := by
    calc
      _ = (q^d-1)*G := by
        rw [show q^(5*d)=(q^d)^5 by rw [← pow_mul]; congr 1; omega]
        unfold G
        ring
      _ = _ := by
        change q^d-1 = _ at hU
        rw [hU,Units.val_mul,IsUnit.unit_spec hG,mul_assoc]
  let U' := U*hG.unit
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
  have hz : x^24-u = P*(u*U') := by
    rw [hx₂₄,show 2*r=3*(R/2)+5*d by omega,pow_add]
    change u*q^(5*d)-u = P*(u*U')
    have hh : q^(5*d)-1=P*U' := hVal
    linear_combination u*hh
  refine ⟨?_,⟨(hq.pow (3*(R/2))).unit*U',?_⟩⟩
  · exact if 4 ∣ R then
      (x^4)^5-(x^4)^4*(q^(R/4))+(x^4)^3*(q^(R/4))^2-
      (x^4)^2*(q^(R/4))^3+(x^4)*(q^(R/4))^4-(q^(R/4))^5
      else (x^8)^2+(x^8)*(q^(R/2))+(q^(R/2))^2
  · simp only [Units.val_mul,IsUnit.unit_spec]
    change _=P*(u*U')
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
