module

public import IndexSharedPeriodValue
public import IndexLiftNewton
public import IndexPlusMiddleCharge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexSharedSix_positive_row (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (hw : w%2=0)
    (hLo : 2 ≤ w) (hHi : 12*w+24 ≤ 3*(d:ℤ))
    (hCap : (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n) {i : IndexCellNumber n}
    (hi : indexCells n i = indexSharedSixCell d w)
    (A : Packed.O[X] × Packed.O[X])
    (hA : ∀ j : IndexCellNumber n, j < i → indexOutput (indexCells n) A j = 0) :
    Prod.map (indexEval p e d (w,false)) (indexEval p e d (w,false))
      (indexRow A (U false (indexOriginSplit d w))) = (0,0) := by
  let m := indexOriginSplit d w
  let B := originPosCell w
  let f := indexEval p e d (w,false)
  let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w false) m
  have hBm := indexOrigin_positive_mem n w hLo hw hCap
  let j := (indexOrder n).symm ⟨_,hBm⟩
  have hj : indexCells n j = B := congrArg Subtype.val ((indexOrder n).apply_symm_apply _)
  have hji := indexCells_positive_first n (i:=j) (by rw [hj]; rfl) (by rw [hi]; rfl)
  have hRoot : f (indexGate B) = 0 :=
    indexOrigin_one h w false (w/2).toNat (by omega) true (by simp only [ite_true]; omega)
  have hRow : indexRow (Prod.map f f A) ((integralPath B.1 B.2).map f) = (0,0) := by
    have hh := indexRow_vanish_of_output (indexCells_allowed n j) (AdjoinRoot.mk_eq_zero.mp (hA j hji))
    rw [hj] at hh
    rw [← indexRow_map]
    exact Prod.ext
      (by simpa [show f (poly B.1 B.2) = 0 from hRoot] using map_dvd f hh.1)
      (by simpa [show f (poly B.1 B.2) = 0 from hRoot] using map_dvd f hh.2)
  have hCross : M.mul ((integralPath B.1 B.2).map f) = indexZeroBlock :=
    indexOrigin_middle_zero h hd w false hw hLo hHi
  suffices hz : ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
      indexRow (Prod.map (g.comp f) (g.comp f) A) ((U false m).map (g.comp f)) = (0,0) by
    have hx (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S) :=
      (indexRow_map (g.comp f) A (U false m)).trans (hz S g)
    exact Prod.ext (indexEqZero_of_locals _ (fun S _ _ g => congrArg Prod.fst (hx S g)))
      (indexEqZero_of_locals _ (fun S _ _ g => congrArg Prod.snd (hx S g)))
  intro S _ _ g
  let F := g.comp f
  have hAdj : (U false m).map F = (M.map g).adj := by
    rw [← Block.map_map,show f = indexEval p e d (w,false) from rfl,indexReverse_at h,Block.map_adj]
  have hc : (M.map g).mul ((integralPath B.1 B.2).map F) = indexZeroBlock := by
    rw [← Block.map_map,← Block.map_mul,hCross]
    simp [indexZeroBlock,Block.map]
  have ha : indexRow (Prod.map F F A) ((integralPath B.1 B.2).map F) = (0,0) := by
    rw [← Block.map_map]
    change indexRow (Prod.map g g (Prod.map f f A)) (((integralPath B.1 B.2).map f).map g) = _
    rw [← indexRow_map,hRow]
    simp
  obtain ⟨l,k,hu⟩ := indexOrigin_positive_pivot h P hp hd w false hw hLo hHi S g
  rw [hAdj]
  exact indexMiddle_charge _ _ _ l k hu hc ha

private theorem indexSharedSix_lift (h : IndexRootParameters p e d) (hd : 400 < d) (w : ℤ)
    {i : IndexCellNumber n} (hi : indexCells n i = indexSharedSixCell d w)
    (hRoot : indexEval p e d (w,false) (indexGate (indexCells n i)) = 0) :
    ∃ x : IndexRootRing p (2*e) d,
      indexLiftReduce p e d x = (indexRootPoint p e d w false : IndexRootRing p e d) ∧
      (indexGate (indexCells n i)).eval₂ (indexRootReduce p (2*e) d) x = 0 := by
  have hs : (indexCells n i).1 = .sixNeg := by rw [hi]; rfl
  have hnd : ¬p ∣ indexParentDegree .sixNeg (indexCells n i).2 := by
    rw [show indexParentDegree .sixNeg (indexCells n i).2=3 by norm_num [indexParentDegree,Mode.slope,split]]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (indexRoot_large_prime h 3 (by omega))
  have hall : allowed .sixNeg (indexCells n i).2 := hs ▸ indexCells_allowed n i
  have hG : indexGate (indexCells n i) = poly .sixNeg (indexCells n i).2 := by simp [indexGate,hs]
  have hRoot' : indexEval p e d (w,false) (poly .sixNeg (indexCells n i).2) = 0 := by
    rw [← hG]
    exact hRoot
  have hder : IsUnit (indexEval p e d (w,false) (indexGate (indexCells n i)).derivative) := by
    rw [hG]
    exact indexLift_parent_derivative h hall hnd (w,false) hRoot'
  exact indexLift_simple (p:=p) (e:=e) (d:=d) (indexGate (indexCells n i))
    (indexRootPoint p e d w false : IndexRootRing p e d) hRoot hder

/-- The origin and the first eighth-slope crossing give a charge at d/3.
The origin is supplied by the earlier positive slope-one condition. -/
theorem indexSharedSix_positive_charge (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs)
    (hd : 400 < d) (w : ℤ) (hw : w%2=0) (hPhase : (w/2-(d:ℤ))%2=0)
    (hLo : 2 ≤ w) (hHi : 12*w+24 ≤ 3*(d:ℤ)) (hCap : (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i = indexSharedSixCell d w) :
    IndexCharged (indexCells n) i p e d (w,false) := by
  classical
  have hRoot : indexEval p e d (w,false) (indexGate (indexCells n i)) = 0 := by
    rw [hi]
    exact indexSharedSix_root h w hw hPhase hHi
  refine ⟨hRoot,?_⟩
  intro A Y hA hY
  obtain ⟨x,hx,hG⟩ := indexSharedSix_lift h hd w hi hRoot
  let f := eval₂RingHom (indexRootReduce p (2*e) d) x
  have hF (B : Packed.O[X]) : indexLiftReduce p e d (f B) = indexEval p e d (w,false) B := by
    change indexLiftReduce p e d (B.eval₂ (indexRootReduce p (2*e) d) x) = _
    rw [indexLiftReduce_eval,hx]
    rfl
  let m := indexOriginSplit d w
  let H := height (indexCells n i).1 (indexCells n i).2
  let V := indexRow A (U false m)
  let T := indexTail false m (H-m)
  have hS : (indexCells n i).1.positive = false := by rw [hi]; rfl
  obtain ⟨hk,hT⟩ := indexSharedSix_last h hd w hw hHi
  change m ≤ _ at hk
  rw [← hi] at hk hT
  change T.map (indexEval p e d (w,false)) = indexZeroBlock at hT
  have hV := indexSharedSix_positive_row h P hp hd w hw hLo hHi hCap hi A hA
  have hV₁ : indexLiftReduce p e d (f V.1) = 0 := (hF _).trans (congrArg Prod.fst hV)
  have hV₂ : indexLiftReduce p e d (f V.2) = 0 := (hF _).trans (congrArg Prod.snd hV)
  have hTA : indexLiftReduce p e d (f T.a) = 0 := (hF _).trans (congrArg Block.a hT)
  have hTB : indexLiftReduce p e d (f T.b) = 0 := (hF _).trans (congrArg Block.b hT)
  have hTC : indexLiftReduce p e d (f T.c) = 0 := (hF _).trans (congrArg Block.c hT)
  have hTD : indexLiftReduce p e d (f T.d) = 0 := (hF _).trans (congrArg Block.d hT)
  have hZero : f (indexPrior (indexCells n) i)*f Y = 0 := by
    rw [← map_mul,hY]
    unfold indexOut integralColumn
    rw [indexRow_choice,integralPath,hS,← Nat.add_sub_of_le hk,indexU_factor,indexRow_mul]
    change f ((indexRow V T).1+(pick (indexCells n i).1 (indexCells n i).2 : Packed.O[X])*
      (indexRow V T).2) = 0
    simp only [indexRow,map_add,map_mul,
      indexLiftReduce_kernel_mul p e d hV₁ hTA,indexLiftReduce_kernel_mul p e d hV₁ hTB,
      indexLiftReduce_kernel_mul p e d hV₂ hTC,indexLiftReduce_kernel_mul p e d hV₂ hTD,
      add_zero,mul_zero]
  have hBand (j : IndexCellNumber n) (hj : j ∈ indexEarlier (indexCells n) i) :
      IsUnit (f (indexGate (indexCells n j))) ∨ indexCells n j = IndexFamily.firstEven.negCell d w := by
    have hs : 0 ≤ indexSpan (indexCells n j) := by unfold indexSpan; positivity
    rcases indexSharedSix_earlier h hd w hHi hi hj (by omega) with hu|hg|hg
    · exact Or.inl (indexLiftReduce_unit ((hF _).symm ▸ hu))
    · exact Or.inr hg
    · have hh := (indexCells_allowed n j).1
      rw [hg] at hh
      change 0 < (-w/2).toNat at hh
      omega
  let E := indexEarlier (indexCells n) i
  by_cases hJ : ∃ j ∈ E, indexCells n j = IndexFamily.firstEven.negCell d w
  · obtain ⟨j,hj,hjEq⟩ := hJ
    have hUnits : IsUnit (f (∏ l ∈ E.erase j, indexGate (indexCells n l))) := by
      rw [map_prod]
      apply IsUnit.prod_iff.mpr
      intro l hl
      obtain ⟨hne,hl⟩ := Finset.mem_erase.mp hl
      exact (hBand l hl).resolve_right (fun hEq => hne (indexCells_inj n (hEq.trans hjEq.symm)))
    have heq : (∏ l ∈ E.erase j, indexGate (indexCells n l))*indexGate (indexCells n j) =
        indexPrior (indexCells n) i := Finset.prod_erase_mul _ _ hj
    have hiM : (indexCells n i).1=.sixNeg := by rw [hi]; rfl
    have hjM : (indexCells n j).1=.eightNeg := by rw [hjEq]; rfl
    have hr : allowed .sixNeg (indexCells n i).2 := hiM ▸ indexCells_allowed n i
    have hR : allowed .eightNeg (indexCells n j).2 := hjM ▸ indexCells_allowed n j
    have hrem : 4*(indexCells n i).2=3*(indexCells n j).2+2*d := by
      rw [hi,hjEq]
      change 4*(2*(d:ℤ)-3*w).toNat=3*(2*(d:ℤ)-4*w).toNat+2*d
      omega
    have hG' : (poly .sixNeg (indexCells n i).2).eval₂ (indexRootReduce p (2*e) d) x = 0 := by
      simpa only [indexGate,hiM] using hG
    obtain ⟨C,M,hM⟩ := indexSharedSix_cofactor h he hr hR hrem x hG'
    change f (poly .eightNeg (indexCells n j).2)*C = _ at hM
    have hValue : f (indexGate (indexCells n j))*C = (p:IndexRootRing p (2*e) d)^e*M := by
      simpa only [indexGate,hjM] using hM
    rw [← heq,map_mul] at hZero
    have hZY : (p:IndexRootRing p (2*e) d)^e*f Y = 0 := by
      apply M.isUnit.mul_left_inj.mp
      rw [zero_mul]
      apply hUnits.mul_left_inj.mp
      rw [zero_mul]
      linear_combination C*hZero-f (∏ l ∈ E.erase j, indexGate (indexCells n l))*f Y*hValue
    have hRed := indexMore_cancel_scalar p (2*e) e e d (by omega) h.prime_nat.ne_zero (f Y) hZY
    rw [indexMoreReduce_double,hF] at hRed
    exact hRed
  · have hQ : IsUnit (f (indexPrior (indexCells n) i)) := by
      rw [indexPrior,map_prod]
      exact IsUnit.prod_iff.mpr (fun j hj => (hBand j hj).resolve_right (fun hEq => hJ ⟨j,hj,hEq⟩))
    rw [← hF,hQ.mul_right_eq_zero.mp hZero,map_zero]


end FibFrame.Gates
