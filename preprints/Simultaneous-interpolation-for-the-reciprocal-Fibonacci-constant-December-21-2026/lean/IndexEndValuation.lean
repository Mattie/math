module

public import IndexEndDef

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

theorem indexEnd_earlier_value {p e d : ℕ} (h : IndexRootParameters p e d)
    (he : e = (Nat.fib d).factorization p) {r r' : ℕ}
    (hr : allowed .oneNeg r) (hr' : allowed .eightNeg r') (hR : 8*r=r'+2*d)
    (x : IndexMoreRing p e d)
    (hx : (poly .oneNeg r).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0) :
    ∃ u : (IndexMoreRing p e d)ˣ,
      (poly .eightNeg r').eval₂ (indexRootReduce p (2*(2*e)) d) x =
        (p:IndexMoreRing p e d)^e*u := by
  let f := indexRootReduce p (2*(2*e)) d
  let q := f Packed.q
  obtain ⟨U,hU⟩ := indexMore_qdiff (m:=2*(2*e)) h he
  have hx₂ : x^2 = q^r := by
    have hP := indexParent_of_root f x hr hx
    simpa [q,indexParentDegree,indexParentCoeff,Mode.slope,Mode.positive,split,minus,signed,rootUnit] using hP
  have hcut : cut .eightNeg r' = false := rfl
  by_cases h₄ : 4 ∣ r'
  · have hD : 2*(d/2)=d := by omega
    have hv : 2*r=r'/4+d/2 := by omega
    have hBox : IsUnit (q^(d/2)-1) := by
      apply indexMoreOne_unit
      have hq : indexMoreOne p e d q = indexRootReduce p e d Packed.q :=
        indexMoreReduce_coeff _ _ _ _ _ _
      rw [map_sub,map_pow,map_one,hq,h.z_coeff,← pow_mul,hD]
      have hz := congrArg Units.val h.z_neg
      simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one] at hz
      rw [hz,show (-1:IndexRootRing p e d)-1 = -2 by ring]
      exact (indexRoot_map_unit h (RingHom.id _) h.prime_two).neg
    have hBoxInv : (q^(d/2)-1) * (↑(hBox.unit⁻¹):IndexMoreRing p e d)=1 := by
      calc
        _ = (↑hBox.unit:IndexMoreRing p e d)*↑hBox.unit⁻¹ :=
          congrArg (fun t : IndexMoreRing p e d => t*↑hBox.unit⁻¹) (IsUnit.unit_spec hBox).symm
        _ = _ := by rw [← Units.val_mul,mul_inv_cancel]; rfl
    have hProd : (q^(d/2)-1)*(q^(d/2)+1) = (p:IndexMoreRing p e d)^e*U := by
      have hh : (q^(d/2))^2 = q^d := by
        rw [← pow_mul]
        exact congrArg (fun k : ℕ => q^k) (by omega)
      calc
        _ = (q^(d/2))^2-1 := by ring
        _ = q^d-1 := by rw [hh]
        _ = _ := hU
    have hHalf : q^(d/2)+1 = (p:IndexMoreRing p e d)^e*(↑(U*hBox.unit⁻¹):IndexMoreRing p e d) := by
      apply hBox.mul_left_inj.mp
      calc
        _ = (p:IndexMoreRing p e d)^e*U := (mul_comm _ _).trans hProd
        _ = ((p:IndexMoreRing p e d)^e*(U:IndexMoreRing p e d))*
            ((q^(d/2)-1)*(↑(hBox.unit⁻¹):IndexMoreRing p e d)) := by rw [hBoxInv,mul_one]
        _ = _ := by rw [Units.val_mul]; ring
    have hx₄ : x^4 = q^(r'/4)*q^(d/2) := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,hx₂,← pow_mul,Nat.mul_comm r 2,hv,pow_add]
    have hC : IsUnit (q^(r'/4)) := ((rootUnit_inv .eightNeg).map f).pow _
    refine ⟨hC.unit*(U*hBox.unit⁻¹),?_⟩
    rw [eval_poly]
    simp only [hcut,Mode.slope,Bool.false_eq_true,ite_false,step,divisor,split,h₄,ite_true,mul_one,
      Nat.reduceMul,Nat.reduceDiv,coeff,signed,minus,decide_true,map_neg,map_pow,rootUnit,Mode.positive]
    change x^4- -(q^(r'/4)) = _
    rw [hx₄,Units.val_mul,IsUnit.unit_spec hC]
    linear_combination (q^(r'/4))*hHalf
  · have h₂ := hr'.2
    have hv : 4*r=r'/2+d := by omega
    have hx₈ : x^8 = q^(r'/2)*q^d := by
      rw [show (8:ℕ)=2*4 by decide,pow_mul,hx₂,← pow_mul,Nat.mul_comm r 4,hv,pow_add]
    have hC : IsUnit (q^(r'/2)) := ((rootUnit_inv .eightNeg).map f).pow _
    refine ⟨hC.unit*U,?_⟩
    rw [eval_poly]
    simp only [hcut,Mode.slope,Bool.false_eq_true,ite_false,step,divisor,split,h₄,mul_one,
      Nat.reduceMul,Nat.reduceDiv,coeff,signed,minus,decide_false,map_pow,rootUnit,Mode.positive]
    change x^8-q^(r'/2) = _
    rw [hx₈,Units.val_mul,IsUnit.unit_spec hC]
    linear_combination (q^(r'/2))*hU

end FibFrame.Gates
