module

public import IndexLateEightGeometry
public import IndexLateEightAlgebra
public import IndexLateEightValue

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexLateEight_lift (h : IndexRootParameters p e d) (hd : 400 < d) (a : IndexLabel)
    {i : IndexCellNumber n} (hs : (indexCells n i).1=.eightNeg)
    (hRoot : indexEval p e d a (indexGate (indexCells n i))=0) :
    ∃ x : IndexMoreRing p e d,
      indexMoreOne p e d x = (indexRootPoint p e d a.1 a.2 : IndexRootRing p e d) ∧
      (indexGate (indexCells n i)).eval₂ (indexRootReduce p (2*(2*e)) d) x=0 := by
  have hG : indexGate (indexCells n i)=poly .eightNeg (indexCells n i).2 := by simp [indexGate,hs]
  have hr : allowed .eightNeg (indexCells n i).2 := hs ▸ indexCells_allowed n i
  have hPrime : 16<p := indexRoot_large_prime h 16 (by omega)
  have hpar : ¬p ∣ indexParentDegree .eightNeg (indexCells n i).2 := by
    unfold indexParentDegree
    norm_num [Mode.slope,split]
    split <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hDer : IsUnit (indexEval p e d a (indexGate (indexCells n i)).derivative) := by
    rw [hG]
    exact indexLift_parent_derivative h hr hpar a (hG ▸ hRoot)
  exact indexMore_lift (indexGate (indexCells n i)) _ hRoot hDer

theorem indexLateEight_cubic_value (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (x : IndexMoreRing p e d) {r R k : ℕ}
    (hr : allowed .eightNeg r) (hR : allowed .sixNeg R)
    (hk : 0 < k) (hp : k < p) (hExp : r*3=4*R+d*k)
    (hx : (poly .eightNeg r).eval₂ (indexRootReduce p (2*(2*e)) d) x=0) :
    ∃ c U : IndexMoreRing p e d, IsUnit U ∧
      (poly .sixNeg R).eval₂ (indexRootReduce p (2*(2*e)) d) x*c=(p:IndexMoreRing p e d)^e*U := by
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  have hPoly : poly .sixNeg R ∣ (X^(16*3)-C (Packed.q^(4*R)) : Packed.O[X]) := by
    apply (indexLateEight_parent_six hR).trans
    have hpow : ((X:Packed.O[X])^12)^4-(C (Packed.q^R))^4=X^(16*3)-C (Packed.q^(4*R)) := by
      rw [← pow_mul,← map_pow,← pow_mul,Nat.mul_comm R 4]
    rw [← hpow]
    exact ⟨_,indexLateEight_power_sub _ _ _⟩
  obtain ⟨M,hM⟩ := indexLateEight_value h he hr hk hp hExp x hx
  obtain ⟨c,hc⟩ := map_dvd f hPoly
  refine ⟨c,M,M.isUnit,?_⟩
  change f (poly .sixNeg R)*c=(p:IndexMoreRing p e d)^e*M
  calc
    _ = f (X^(16*3)-C (Packed.q^(4*R))) := hc.symm
    _ = _ := hM

theorem indexLateEight_finish (h : IndexRootParameters p e d) (he : e=(Nat.fib d).factorization p)
    (hd : 400 < d) (w : ℤ) (hU : 12*w+24 ≤ 9*(d:ℤ))
    {i : IndexCellNumber n} (hi : indexCells n i=indexPlusNegCell d w)
    (hRoot : indexEval p e d (w,true) (indexGate (indexCells n i))=0)
    (A V : Packed.O[X] × Packed.O[X]) (P Y : Packed.O[X]) (E : Finset (IndexCellNumber n))
    (hP : P≠0) (hPQ : P*(∏ j ∈ E,indexGate (indexCells n j))=indexPrior (indexCells n) i)
    (hY : indexPrior (indexCells n) i*Y=indexOut (indexCells n i) A)
    (hV : indexRow A (U false (indexTailSixSplit d w))=(P*V.1,P*V.2))
    (hV0 : Prod.map (indexEval p e d (w,true)) (indexEval p e d (w,true)) V=(0,0))
    (hClass : ∀ j ∈ E, IsUnit (indexEval p e d (w,true) (indexGate (indexCells n j))) ∨
      indexCells n j=indexLateEightCubic d w) : indexEval p e d (w,true) Y=0 := by
  classical
  have hs : (indexCells n i).1=.eightNeg := by rw [hi]; rfl
  have hsign : (indexCells n i).1.positive=false := by rw [hs]; rfl
  have hG : indexGate (indexCells n i)=poly .eightNeg (indexCells n i).2 := by simp [indexGate,hs]
  have hr : allowed .eightNeg (indexCells n i).2 := hs ▸ indexCells_allowed n i
  have hPrime : 16<p := indexRoot_large_prime h 16 (by omega)
  obtain ⟨x,hx,hRx⟩ := indexLateEight_lift h hd (w,true) hs hRoot
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  let z : IndexMoreRing p e d := (p:IndexMoreRing p e d)^e
  let m := indexTailSixSplit d w
  let H := height (indexCells n i).1 (indexCells n i).2
  let Q := ∏ j ∈ E,indexGate (indexCells n j)
  obtain ⟨hm,hT⟩ := indexLateEight_last h hd w true hU
  change m ≤ _ at hm
  rw [← hi] at hm hT
  have hQuot := indexLateEight_polynomial_quotient m (H-m) (Nat.add_sub_of_le hm) hsign
    A V P Q Y hP hPQ hY hV
  have hD := indexLateEight_two_dvd x (w,true) hx V (indexTail false m (H-m)) hV0 hT
    (pick (indexCells n i).1 (indexCells n i).2)
  change z^2 ∣ f _ at hD
  rw [← hQuot,map_mul] at hD
  obtain ⟨u,hu⟩ := hD
  have hz4 : z^4=0 := by
    dsimp [z]
    rw [← pow_mul (p:IndexMoreRing p e d) e 4,show e*4=2*(2*e) by omega]
    exact indexMoreRoot_pow_zero p (2*(2*e)) d
  have hz : z^2*(f Q*f Y)=0 := by
    rw [hu,← mul_assoc,← pow_add,hz4,zero_mul]
  let a := fun j : IndexCellNumber n => if indexCells n j=indexLateEightCubic d w then 1 else 0
  have hWeight : (∑ j ∈ E,a j) ≤ 1 := by
    unfold a
    rw [← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro j hj l hl
    exact indexCells_inj n ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hl).2.symm)
  have hEach (j : IndexCellNumber n) (hj : j ∈ E) :
      ∃ c U : IndexMoreRing p e d, IsUnit U ∧ f (indexGate (indexCells n j))*c=z^(a j)*U := by
    by_cases hJ : indexCells n j=indexLateEightCubic d w
    · have hjM : (indexCells n j).1=.sixNeg := by rw [hJ]; rfl
      have hrJ : allowed .sixNeg (indexCells n j).2 := hjM ▸ indexCells_allowed n j
      have hExp : (indexCells n i).2*3=4*(indexCells n j).2+d*2 := by
        rw [hi,hJ]
        change (6*(d:ℤ)-4*w).toNat*3=4*(4*(d:ℤ)-3*w).toNat+d*2
        omega
      obtain ⟨c,U,hU,hc⟩ := indexLateEight_cubic_value h he x hr hrJ
        (by decide) (by omega) hExp (hG ▸ hRx)
      refine ⟨c,U,hU,?_⟩
      simpa only [f,indexGate,hjM,a,hJ,ite_true,pow_one,z,coe_eval₂RingHom,indexLateEightCubic] using hc
    · have hUnit := (hClass j hj).resolve_right hJ
      refine ⟨1,f (indexGate (indexCells n j)),indexMoreOne_unit _ ?_,?_⟩
      · exact (indexLateEight_eval_reduce x (w,true) hx _).symm ▸ hUnit
      · simp [a,hJ]
  have hc := indexLateEight_cancel_product E (fun j => f (indexGate (indexCells n j)))
    z (f Y) a 2 1 hEach hWeight (by simpa only [Q,map_prod] using hz)
  have hf : (p:IndexMoreRing p e d)^(3*e)*f Y=0 := by
    rw [Nat.mul_comm 3 e,pow_mul (p:IndexMoreRing p e d) e 3]
    exact hc
  have hRed : indexMoreOne p e d (f Y)=0 :=
    indexMore_cancel_scalar p (2*(2*e)) (3*e) e d (by omega) h.prime_nat.ne_zero (f Y) hf
  rw [indexLateEight_eval_reduce x (w,true) hx Y] at hRed
  exact hRed

end FibFrame.Gates
