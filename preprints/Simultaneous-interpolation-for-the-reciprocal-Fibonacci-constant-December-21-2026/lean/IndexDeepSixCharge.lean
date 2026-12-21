module

public import IndexDeepSixGeometry
public import IndexDeepSixValue
public import IndexEndCharge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {p e d n : ℕ}

/-- The divided origin row and three later zero products leave three primary
powers after the gate at d/4 has been paid for. -/
theorem indexDeepSix_triple (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs)
    (hd : 400 < d) (w : ℤ) (hw : w%4=0) (hLo : w ≤ -2 ∨ 2 ≤ w)
    (hHi : 12*w+24 ≤ 3*(d:ℤ)) (hCap : (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.fourth.negCell d w) :
    IndexTripleCharged (indexCells n) i p e d (w,true) := by
  classical
  intro x hx hG A Y hA hY
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  let k := indexOriginSplit d w
  let E := indexEarlierHigh (indexCells n) i k
  let F := ∏ j ∈ indexEarlierLow (indexCells n) i k,indexGate (indexCells n j)
  let Q := ∏ j ∈ E,indexGate (indexCells n j)
  let z : IndexMoreRing p e d := (p:IndexMoreRing p e d)^e
  have hF (B : Packed.O[X]) : indexMoreOne p e d (f B) = indexEval p e d (w,true) B := by
    change indexMoreReduce p (2*(2*e)) e d _ (B.eval₂ (indexRootReduce p (2*(2*e)) d) x) = _
    unfold indexMoreOne at hx
    rw [indexMoreReduce_eval,hx]
    rfl
  have hsgn : (indexCells n i).1.positive = false := by rw [hi,IndexFamily.negCell_sign]
  obtain ⟨⟨v,hv⟩,⟨u,hu⟩⟩ := indexEarlierLow_row (indexCells_inj n) (indexCells_allowed n) i k A hA
  let V := (v,u)
  have hV : indexRow A (U false k) = (F*V.1,F*V.2) := by
    rw [← hsgn]
    exact Prod.ext hv hu
  have hV₀ := indexOrigin_prefix_row h P hp hd w true (by omega) hLo hHi hCap hsgn A hA V hV
  have hdvd (B : Packed.O[X]) (hB : indexEval p e d (w,true) B=0) : z ∣ f B := by
    apply indexMoreReduce_kernel_dvd _ _ _ _ _
    change indexMoreOne p e d (f B) = 0
    exact (hF B).trans hB
  obtain ⟨v',hv'⟩ := hdvd V.1 (congrArg Prod.fst hV₀)
  obtain ⟨u',hu'⟩ := hdvd V.2 (congrArg Prod.snd hV₀)
  have hLiftV : Prod.map f f V = (z*v',z*u') := Prod.ext hv' hu'
  obtain ⟨a,b,c,hHeight,ha,hb,hc⟩ := indexDeepSix_tails h hd w hw hHi
  change k+a+b+c = _ at hHeight
  rw [← hi] at hHeight
  let T := indexTail false k (a+b+c)
  obtain ⟨L,hL⟩ := indexEnd_scale_of_zero x (w,true) hx (indexTail false k a) ha
  obtain ⟨M,hM⟩ := indexEnd_scale_of_zero x (w,true) hx (indexTail false (k+a) b) hb
  obtain ⟨N,hN⟩ := indexEnd_scale_of_zero x (w,true) hx (indexTail false (k+a+b) c) hc
  have hT : T.map f = ((L.mul M).mul N).scale (z^3) := by
    unfold T
    rw [indexTail_add,indexTail_add]
    simp only [Nat.add_assoc,Block.map_mul] at hL hM hN ⊢
    rw [hL,hM,hN,Block.scale_mul,Block.scale_mul]
    congr 1
    ring
  have hz₄ : z^4 = 0 := by
    dsimp [z]
    rw [← pow_mul,show e*4=2*(2*e) by omega]
    exact indexMoreRoot_pow_zero p (2*(2*e)) d
  have hZero : Prod.map f f (indexRow V T) = (0,0) := by
    rw [indexRow_map,hLiftV,hT]
    apply Prod.ext
    · change z*v'*(z^3*((L.mul M).mul N).a)+z*u'*(z^3*((L.mul M).mul N).c)=0
      calc
        _ = z^4*(v'*((L.mul M).mul N).a+u'*((L.mul M).mul N).c) := by ring
        _ = 0 := by rw [hz₄,zero_mul]
    · change z*v'*(z^3*((L.mul M).mul N).b)+z*u'*(z^3*((L.mul M).mul N).d)=0
      calc
        _ = z^4*(v'*((L.mul M).mul N).b+u'*((L.mul M).mul N).d) := by ring
        _ = 0 := by rw [hz₄,zero_mul]
  have hQF : F*Q = indexPrior (indexCells n) i := (indexEarlier_split (indexCells n) i k).symm
  have hF0 : F ≠ 0 :=
    (monic_prod_of_monic _ _ (fun j _ => monic (indexCells n j).1 (indexCells n j).2)).ne_zero
  have hQuot : Q*Y=(indexRow V T).1+
      (pick (indexCells n i).1 (indexCells n i).2 : Packed.O[X])*(indexRow V T).2 := by
    apply mul_left_cancel₀ hF0
    rw [← mul_assoc,hQF,hY]
    unfold indexOut integralColumn
    rw [indexRow_choice,integralPath,← hHeight,show k+a+b+c=k+(a+b+c) by omega,
      hsgn,indexU_factor,indexRow_mul,hV]
    simp only [T,indexRow]
    ring
  have hz : f Q*f Y=0 := by
    rw [← map_mul,hQuot,map_add,map_mul,
      show f (indexRow V T).1=0 from congrArg Prod.fst hZero,
      show f (indexRow V T).2=0 from congrArg Prod.snd hZero,mul_zero,add_zero]
  have hBand (j : IndexCellNumber n) (hj : j ∈ E) :
      IsUnit (f (indexGate (indexCells n j))) ∨ indexCells n j = IndexFamily.firstEven.negCell d w := by
    rcases indexDeepSix_earlier h hd w hw hHi hi hj with hu|hjEq
    · exact Or.inl (indexMoreOne_unit _ ((hF _).symm ▸ hu))
    · exact Or.inr hjEq
  by_cases hJ : ∃ j ∈ E, indexCells n j = IndexFamily.firstEven.negCell d w
  · obtain ⟨j,hj,hjEq⟩ := hJ
    let U := f (∏ l ∈ E.erase j,indexGate (indexCells n l))
    have hU : IsUnit U := by
      unfold U
      rw [map_prod]
      apply IsUnit.prod_iff.mpr
      intro l hl
      obtain ⟨hne,hl⟩ := Finset.mem_erase.mp hl
      exact (hBand l hl).resolve_right (fun he => hne (indexCells_inj n (he.trans hjEq.symm)))
    have hiM : (indexCells n i).1=.sixNeg := by rw [hi]; rfl
    have hjM : (indexCells n j).1=.eightNeg := by rw [hjEq]; rfl
    have hr : allowed .sixNeg (indexCells n i).2 := hiM ▸ indexCells_allowed n i
    have hR : allowed .eightNeg (indexCells n j).2 := hjM ▸ indexCells_allowed n j
    have hrem : 4*(indexCells n i).2=3*(indexCells n j).2+10*d := by
      rw [hi,hjEq]
      change 4*(4*(d:ℤ)-3*w).toNat=3*(2*(d:ℤ)-4*w).toNat+10*d
      omega
    have hG' : (poly .sixNeg (indexCells n i).2).eval₂ (indexRootReduce p (2*(2*e)) d) x=0 := by
      simpa only [indexGate,hiM] using hG
    obtain ⟨C,W,hW⟩ := indexDeepSix_cofactor h he hr hR hrem x hG'
    change f (poly .eightNeg (indexCells n j).2)*C = _ at hW
    have hVal : f (indexGate (indexCells n j))*C=z*W := by simpa only [indexGate,hjM] using hW
    have hProd : (∏ l ∈ E.erase j,indexGate (indexCells n l))*indexGate (indexCells n j)=Q :=
      Finset.prod_erase_mul _ _ hj
    rw [← hProd,map_mul] at hz
    change U*f (indexGate (indexCells n j))*f Y=0 at hz
    have hZY : z*f Y=0 := by
      apply W.isUnit.mul_left_inj.mp
      rw [zero_mul]
      apply hU.mul_left_inj.mp
      rw [zero_mul]
      linear_combination C*hz-U*f Y*hVal
    exact indexMore_cancel_scalar p _ e (3*e) d (by omega) h.prime_nat.ne_zero (f Y) hZY
  · have hQ : IsUnit (f Q) := by
      rw [show Q = _ from rfl,map_prod]
      exact IsUnit.prod_iff.mpr (fun j hj => (hBand j hj).resolve_right (fun he => hJ ⟨j,hj,he⟩))
    change indexMoreThree p e d (f Y) = 0
    rw [hQ.mul_right_eq_zero.mp hz,map_zero]


end FibFrame.Gates
