module

public import IndexEndGeometry
public import IndexEndValuation
public import IndexMoreTriple

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {p e d n : ℕ}

private theorem indexEnd_scale_mul {R : Type*} [CommRing R] (x y : R) (A B : Block R) :
    (A.scale x).mul (B.scale y) = (A.mul B).scale (x*y) := by
  apply Block.ext_parts <;> simp only [Block.scale,Block.mul] <;> ring

theorem indexEnd_scale_of_zero (x : IndexMoreRing p e d) (j : IndexLabel)
    (hx : indexMoreOne p e d x = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))
    (M : Block Packed.O[X]) (hM : M.map (indexEval p e d j) = indexZeroBlock) :
    ∃ B : Block (IndexMoreRing p e d), M.map (eval₂RingHom (indexRootReduce p (2*(2*e)) d) x) =
      B.scale ((p:IndexMoreRing p e d)^e) := by
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  have hh (P : Packed.O[X]) : indexMoreOne p e d (f P) = indexEval p e d j P := by
    unfold indexMoreOne
    change indexMoreReduce p (2*(2*e)) e d _ (P.eval₂ (indexRootReduce p (2*(2*e)) d) x) = _
    unfold indexMoreOne at hx
    rw [indexMoreReduce_eval,hx]
    rfl
  let A := M.map f
  have hD (z : IndexMoreRing p e d) (hz : indexMoreOne p e d z = 0) :
      (p:IndexMoreRing p e d)^e ∣ z := indexMoreReduce_kernel_dvd _ _ _ _ _ hz
  have ha := hD A.a (by change indexMoreOne p e d (f M.a) = 0; rw [hh]; exact congrArg Block.a hM)
  have hb := hD A.b (by change indexMoreOne p e d (f M.b) = 0; rw [hh]; exact congrArg Block.b hM)
  have hc := hD A.c (by change indexMoreOne p e d (f M.c) = 0; rw [hh]; exact congrArg Block.c hM)
  have hd := hD A.d (by change indexMoreOne p e d (f M.d) = 0; rw [hh]; exact congrArg Block.d hM)
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  exact ⟨⟨a,b,c,d⟩,Block.ext_parts ha hb hc hd⟩

private theorem indexEnd_high_tail_zero (x : IndexMoreRing p e d) (j : IndexLabel)
    (hx : indexMoreOne p e d x = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))
    (k a b c : ℕ)
    (ha : (indexTail false k a).map (indexEval p e d j) = indexZeroBlock)
    (hb : (indexTail false (k+a) b).map (indexEval p e d j) = indexZeroBlock)
    (hc : (indexTail false (k+a+b) c).map (indexEval p e d j) = indexZeroBlock) :
    ((indexTail false k (a+b+c)).map (eval₂RingHom (indexRootReduce p (2*(2*e)) d) x)).scale
      ((p:IndexMoreRing p e d)^e) = indexZeroBlock := by
  obtain ⟨A,hA⟩ := indexEnd_scale_of_zero x j hx _ ha
  obtain ⟨B,hB⟩ := indexEnd_scale_of_zero x j hx _ hb
  obtain ⟨C,hC⟩ := indexEnd_scale_of_zero x j hx _ hc
  rw [indexTail_add,indexTail_add]
  simp only [Nat.add_assoc,Block.map_mul] at hA hB hC ⊢
  rw [hA,hB,hC,indexEnd_scale_mul,indexEnd_scale_mul,Block.scale_scale]
  have hz : ((p:IndexMoreRing p e d)^e)^4=0 := by
    rw [← pow_mul,show e*4=2*(2*e) by omega]
    exact indexMoreRoot_pow_zero p (2*(2*e)) d
  have hh : ((p:IndexMoreRing p e d)^e)*(((p:IndexMoreRing p e d)^e)*
        ((p:IndexMoreRing p e d)^e)*((p:IndexMoreRing p e d)^e)) = 0 := by
    convert hz using 1
    ring
  rw [hh]
  simp only [Block.scale,zero_mul,indexZeroBlock]

theorem indexEnd_oneNeg_twice (h : IndexRootParameters p e d) (he : e=(Nat.fib d).factorization p)
    (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%4=2 ∨ w%4=0 ∧ s=false)
    (hLo : 12*w+24 ≤ 15*(d:ℤ)) {i : IndexCellNumber n}
    (hi : indexCells n i = IndexFamily.fifth.negCell d w) :
    IndexEndDoubleCharged (indexCells n) i p e d (w,s) := by
  classical
  intro x hx hRx A Y hA hY
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  let k := indexEndTrim d w
  let E := indexEarlierHigh (indexCells n) i k
  let P := ∏ j ∈ indexEarlierLow (indexCells n) i k, indexGate (indexCells n j)
  let Q := ∏ j ∈ E, indexGate (indexCells n j)
  let z : IndexMoreRing p e d := (p:IndexMoreRing p e d)^e
  have hF (B : Packed.O[X]) : indexMoreOne p e d (f B) = indexEval p e d (w,s) B := by
    unfold indexMoreOne
    change indexMoreReduce p (2*(2*e)) e d _ (B.eval₂ (indexRootReduce p (2*(2*e)) d) x) = _
    unfold indexMoreOne at hx
    rw [indexMoreReduce_eval,hx]
    rfl
  have hsgn : (indexCells n i).1.positive = false := by rw [hi,IndexFamily.negCell_sign]
  have hTrim := indexTrim_bounds (15*(d:ℤ)-12*w) (by omega)
  change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hTrim
  have hUnitOr (j : IndexCellNumber n) (hj : j ∈ E) :
      IsUnit (f (indexGate (indexCells n j))) ∨ indexCells n j = indexPlusNegCell d w := by
    obtain ⟨hJ,hH⟩ := Finset.mem_filter.mp hj
    have hjs := (Finset.mem_filter.mp hJ).2.2.trans hsgn
    have hS := (indexSpan_height (indexCells n j)).1
    have hC := indexGateCenter_eq_span (indexCells n j) w
    simp only [hjs,Bool.false_eq_true,ite_false] at hC
    rcases indexEnd_earlier h hd w s hw (by omega) hi hJ (by omega) with hu|hh
    · exact Or.inl (indexMoreOne_unit _ ((hF _).symm ▸ hu))
    · exact Or.inr hh
  obtain ⟨a,b,c,hHeight,ha,hb,hc⟩ := indexEnd_three_tails h hd w s (indexEndPhase_even hw) hLo
  change k+a+b+c = _ at hHeight
  rw [← hi] at hHeight
  let T := indexTail false k (a+b+c)
  have hT : (T.map f).scale z = indexZeroBlock := indexEnd_high_tail_zero x (w,s) hx k a b c ha hb hc
  obtain ⟨⟨v,hv⟩,⟨u,hu⟩⟩ := indexEarlierLow_row (indexCells_inj n)
    (indexCells_allowed n) i k A hA
  have hVU : indexRow A (U (indexCells n i).1.positive k) = (P*v,P*u) := Prod.ext hv hu
  have hPQ : P*Q = indexPrior (indexCells n) i := (indexEarlier_split (indexCells n) i k).symm
  have hP : P ≠ 0 :=
    (monic_prod_of_monic _ _ (fun j _ => monic (indexCells n j).1 (indexCells n j).2)).ne_zero
  have hq : Q*Y = (indexRow (v,u) T).1+(pick (indexCells n i).1 (indexCells n i).2:Packed.O[X])*(indexRow (v,u) T).2 := by
    apply mul_left_cancel₀ hP
    rw [← mul_assoc,hPQ,hY]
    unfold indexOut integralColumn
    rw [indexRow_choice,integralPath,← hHeight,show k+a+b+c=k+(a+b+c) by omega,
      indexU_factor,indexRow_mul,hVU,hsgn]
    simp only [T,indexRow]
    ring
  have hz : z*(f Q*f Y)=0 := by
    rw [← map_mul,hq]
    simp only [indexRow,map_add,map_mul]
    have h₁ : z*f T.a = 0 := congrArg Block.a hT
    have h₂ : z*f T.b = 0 := congrArg Block.b hT
    have h₃ : z*f T.c = 0 := congrArg Block.c hT
    have h₄ : z*f T.d = 0 := congrArg Block.d hT
    linear_combination f v*h₁+f u*h₃+f (pick (indexCells n i).1 (indexCells n i).2:Packed.O[X])*(f v*h₂+f u*h₄)
  have hcancel : z^2*f Y=0 := by
    by_cases hE : ∃ j ∈ E, indexCells n j = indexPlusNegCell d w
    · obtain ⟨j,hj,hjEq⟩ := hE
      have hg : IsUnit (f (∏ l ∈ E.erase j, indexGate (indexCells n l))) := by
        rw [map_prod]
        apply IsUnit.prod_iff.mpr
        intro l hl
        obtain ⟨hne,hl'⟩ := Finset.mem_erase.mp hl
        exact (hUnitOr l hl').resolve_right (fun he' => hne (indexCells_inj n (he'.trans hjEq.symm)))
      have hrm : 8*(indexCells n i).2 = (indexCells n j).2+2*d := by
        rw [hi,hjEq]
        change 8*((2*(d:ℤ)-w)/2).toNat = (6*(d:ℤ)-4*w).toNat+2*d
        have hwe := indexEndPhase_even hw
        omega
      have hmi : (indexCells n i).1 = .oneNeg := by rw [hi]; rfl
      have hmj : (indexCells n j).1 = .eightNeg := by rw [hjEq]; rfl
      have hri : allowed .oneNeg (indexCells n i).2 := hmi ▸ indexCells_allowed n i
      have hrj : allowed .eightNeg (indexCells n j).2 := hmj ▸ indexCells_allowed n j
      have hx' : (poly .oneNeg (indexCells n i).2).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0 := by
        simpa only [indexGate,hmi] using hRx
      obtain ⟨M,hM⟩ := indexEnd_earlier_value h he hri hrj hrm x hx'
      change f (poly .eightNeg (indexCells n j).2) = _ at hM
      have hVal : f (indexGate (indexCells n j)) = z*M := by simpa only [indexGate,hmj] using hM
      have hProd : (∏ l ∈ E.erase j, indexGate (indexCells n l))*indexGate (indexCells n j) = Q :=
        Finset.prod_erase_mul _ _ hj
      rw [← hProd,map_mul,hVal] at hz
      apply M.isUnit.mul_left_inj.mp
      rw [zero_mul]
      apply hg.mul_left_inj.mp
      rw [zero_mul]
      linear_combination hz
    · have hQ : IsUnit (f Q) := by
        rw [show Q = _ from rfl,map_prod]
        exact IsUnit.prod_iff.mpr (fun j hj => (hUnitOr j hj).resolve_right (fun he' => hE ⟨j,hj,he'⟩))
      apply hQ.mul_left_inj.mp
      rw [zero_mul]
      linear_combination z*hz
  have hcancel' : (p:IndexMoreRing p e d)^(2*e)*f Y=0 := by
    have hExp : (p:IndexMoreRing p e d)^(2*e) = z^2 := by
      calc
        _ = (p:IndexMoreRing p e d)^(e*2) := congrArg (fun t : ℕ => (p:IndexMoreRing p e d)^t) (by omega)
        _ = _ := pow_mul _ _ _
    rw [hExp]
    exact hcancel
  change indexLiftReduce p (2*e) d (f Y) = 0
  rw [← indexMoreReduce_double p (2*e) d (by omega)]
  exact indexMore_cancel_scalar p _ (2*e) (2*e) d (by omega) h.prime_nat.ne_zero (f Y) hcancel'

end FibFrame.Gates
