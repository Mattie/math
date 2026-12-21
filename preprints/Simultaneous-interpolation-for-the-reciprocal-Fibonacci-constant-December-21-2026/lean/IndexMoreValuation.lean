module

public import IndexMoreReduce

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSample
namespace FibFrame

abbrev IndexMoreRing (p e d : ℕ) := IndexRootRing p (2*(2*e)) d
def indexMoreOne (p e d : ℕ) : IndexMoreRing p e d →+* IndexRootRing p e d :=
  indexMoreReduce p (2*(2*e)) e d (by omega)
def indexMoreTwo (p e d : ℕ) : IndexMoreRing p e d →+* IndexRootRing p (2*e) d :=
  indexLiftReduce p (2*e) d
def indexMoreThree (p e d : ℕ) : IndexMoreRing p e d →+* IndexRootRing p (3*e) d :=
  indexMoreReduce p (2*(2*e)) (3*e) d (by omega)

theorem indexMoreOne_eq (p e d : ℕ) :
    indexMoreOne p e d = (indexLiftReduce p e d).comp (indexMoreTwo p e d) := by
  unfold indexMoreOne indexMoreTwo
  have h₁ := indexMoreReduce_double p e d (by omega)
  have h₂ := indexMoreReduce_double p (2*e) d (by omega)
  rw [← h₁,← h₂]
  exact (indexMoreReduce_comp _ _ _ _ _ _ _).symm

theorem indexMoreOne_unit {p e d : ℕ} (x : IndexMoreRing p e d)
    (hx : IsUnit (indexMoreOne p e d x)) : IsUnit x := by
  rw [indexMoreOne_eq,RingHom.comp_apply] at hx
  exact indexLiftReduce_unit (indexLiftReduce_unit hx)

theorem indexMore_lift {p e d : ℕ} (G : Packed.O[X]) (x : IndexRootRing p e d)
    (hx : G.eval₂ (indexRootReduce p e d) x = 0)
    (hd : IsUnit (G.derivative.eval₂ (indexRootReduce p e d) x)) :
    ∃ y : IndexMoreRing p e d, indexMoreOne p e d y = x ∧
      G.eval₂ (indexRootReduce p (2*(2*e)) d) y = 0 := by
  obtain ⟨z,hz,hG⟩ := indexLift_simple G x hx hd
  have hd' : IsUnit (G.derivative.eval₂ (indexRootReduce p (2*e) d) z) := by
    apply indexLiftReduce_unit
    rwa [indexLiftReduce_eval,hz]
  obtain ⟨y,hy,hGy⟩ := indexLift_simple G z hG hd'
  refine ⟨y,?_,hGy⟩
  rw [indexMoreOne_eq,RingHom.comp_apply,indexMoreTwo,hy,hz]

theorem indexMore_qdiff {p e d m : ℕ} (h : IndexRootParameters p e d)
    (he : e = (Nat.fib d).factorization p) :
    ∃ u : (IndexRootRing p m d)ˣ,
      (indexRootReduce p m d Packed.q)^d-1 = (p:IndexRootRing p m d)^e*u := by
  let R := ZMod (p^m)
  let Q := ratioU R
  let A := alphaU R
  let f := indexRootBase p m d
  let v := Nat.fib d / p^e
  have hv : ¬p ∣ v := by
    rw [show v = Nat.fib d / p^e from rfl,he]
    exact Nat.not_dvd_ordCompl h.prime_nat (Nat.fib_pos.mpr h.d_pos).ne'
  have hprod : p^e*v = Nat.fib d := by
    change p^e*(Nat.fib d / p^e) = _
    rw [he]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have hD : IsUnit (FibonacciSample.delta R) := by
    have h₅ : IsUnit (5:ModGolden p m) := unit_nat_mod h.prime_nat h.prime_five
    rw [← FibonacciSample.delta_sq R,pow_two] at h₅
    exact isUnit_of_mul_isUnit_left h₅
  have hV : IsUnit (v:ModGolden p m) := unit_nat_mod h.prime_nat hv
  let u := (-(A^d)⁻¹*hD.unit*hV.unit).map f.toMonoidHom
  refine ⟨u,?_⟩
  have hh := ratioU_pow_sub R d
  have hF : (Nat.fib d:ModGolden p m) = (p:ModGolden p m)^e * v := by
    rw [← hprod,Nat.cast_mul,Nat.cast_pow]
  have hh' : (Q:ModGolden p m)^d-1 = (p:ModGolden p m)^e *
      (↑ (-(A^d)⁻¹*hD.unit*hV.unit):ModGolden p m) := by
    apply (Units.isUnit (A^d)).mul_left_inj.mp
    rw [hF,Units.val_pow_eq_pow_val] at hh
    change (A:ModGolden p m)^d*(1-(Q:ModGolden p m)^d) = _ at hh
    simp only [Units.val_mul,Units.val_neg]
    rw [IsUnit.unit_spec hD,IsUnit.unit_spec hV]
    have hA := Units.mul_inv (A^d)
    simp only [Units.val_pow_eq_pow_val] at hA ⊢
    linear_combination -hh+(p:ModGolden p m)^e*(v:ModGolden p m)*FibonacciSample.delta R*hA
  change (f (reduce p m Packed.q))^d-1 = _
  rw [indexReduce_q,← map_pow,← map_one f,← map_sub,hh',map_mul,map_pow,map_natCast]
  rfl

namespace Gates

/-- At a root lifted from the later 8− gate, the preceding 8− gate
has exactly the ordinary primary valuation. -/
theorem indexMore_earlier_value {p e d : ℕ} (h : IndexRootParameters p e d)
    (he : e = (Nat.fib d).factorization p) {r r' : ℕ}
    (hr : allowed .eightNeg r) (_hr' : allowed .eightNeg r') (hR : r=r'+4*d)
    (x : IndexMoreRing p e d)
    (hx : (poly .eightNeg r).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0) :
    ∃ u : (IndexMoreRing p e d)ˣ,
      (poly .eightNeg r').eval₂ (indexRootReduce p (2*(2*e)) d) x =
        (p:IndexMoreRing p e d)^e*u := by
  let f := indexRootReduce p (2*(2*e)) d
  let q := f Packed.q
  obtain ⟨U,hU⟩ := indexMore_qdiff (m:=2*(2*e)) h he
  have hu2 : IsUnit (q^d+1) := by
    apply indexMoreOne_unit
    have hq : indexMoreOne p e d q = indexRootReduce p e d Packed.q :=
      indexMoreReduce_coeff _ _ _ _ _ _
    rw [map_add,map_pow,map_one,hq,h.z_coeff,← pow_mul,Nat.mul_comm,pow_mul]
    have hh := congrArg Units.val h.z_neg
    simp only [Units.val_pow_eq_pow_val] at hh
    have hh' : (indexRootZ p e d : IndexRootRing p e d)^d = -1 := by
      simpa only [Units.val_neg,Units.val_one] using hh
    rw [hh',neg_sq,one_pow,one_add_one_eq_two]
    exact indexRoot_map_unit h (RingHom.id _) h.prime_two
  have hU2 : q^(2*d)-1 = (p:IndexMoreRing p e d)^e*(U*hu2.unit : (IndexMoreRing p e d)ˣ).val := by
    calc
      q^(2*d)-1 = (q^d-1)*(q^d+1) := by
        have hh : q^(2*d) = (q^d)^2 := by
          rw [← pow_mul]
          exact congrArg (fun k : ℕ => q^k) (Nat.mul_comm 2 d)
        rw [hh]
        ring
      _ = _ := by rw [hU,Units.val_mul,IsUnit.unit_spec hu2,mul_assoc]
  have hP := indexParent_of_root f x hr hx
  have hcut : cut .eightNeg r' = false := rfl
  by_cases h₄ : 4 ∣ r'
  · have h₄' : 4 ∣ r := by omega
    have hv : r/4=r'/4+d := by omega
    have hC : IsUnit (q^(r'/4)) := ((rootUnit_inv .eightNeg).map f).pow _
    simp only [indexParentDegree,Mode.slope,split,minus,h₄',ite_true,decide_true,
      Nat.reduceMul,Nat.reduceDiv,indexParentCoeff,signed,map_neg,map_pow,rootUnit,Mode.positive,
      Bool.false_eq_true,ite_false,hv,pow_add,map_mul,map_pow] at hP
    change x^4 = -(q^(r'/4)*q^d) at hP
    refine ⟨-hC.unit*U,?_⟩
    rw [eval_poly]
    simp only [hcut,Mode.slope,Bool.false_eq_true,ite_false,
      step,divisor,split,h₄,ite_true,mul_one,Nat.reduceMul,Nat.reduceDiv,
      coeff,signed,minus,decide_true,map_neg,map_pow,rootUnit,Mode.positive]
    change x^4- -(q^(r'/4)) = _
    rw [hP,Units.val_mul,Units.val_neg,IsUnit.unit_spec hC]
    linear_combination -(q^(r'/4))*hU
  · have h₄' : ¬ 4 ∣ r := by omega
    have hv : r/2=r'/2+2*d := by omega
    have hC : IsUnit (q^(r'/2)) := ((rootUnit_inv .eightNeg).map f).pow _
    simp only [indexParentDegree,Mode.slope,split,minus,h₄',ite_false,decide_false,
      Nat.reduceMul,Nat.reduceDiv,indexParentCoeff,signed,map_pow,rootUnit,Mode.positive,
      Bool.false_eq_true,hv,pow_add,map_mul,map_pow] at hP
    change x^8 = q^(r'/2)*q^(2*d) at hP
    refine ⟨hC.unit*(U*hu2.unit),?_⟩
    rw [eval_poly]
    simp only [hcut,Mode.slope,Bool.false_eq_true,ite_false,
      step,divisor,split,h₄,mul_one,Nat.reduceMul,Nat.reduceDiv,
      coeff,signed,minus,decide_false,map_pow,rootUnit,Mode.positive]
    change x^8-q^(r'/2) = _
    rw [hP,Units.val_mul,IsUnit.unit_spec hC]
    linear_combination (q^(r'/2))*hU2

end Gates
end FibFrame
