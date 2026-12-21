module

public import IndexSharedPeriodOriginRow
public import IndexSharedPeriodValue
public import IndexLiftNewton

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {p e d n : ℕ}

private theorem indexSharedSix_neg_lift (h : IndexRootParameters p e d) (hd : 400 < d) (w : ℤ)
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


private theorem indexSharedSix_negative_finish (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (hd : 400 < d) (w : ℤ) (hw : w%2=0)
    (hHi : 12*w+24 ≤ 3*(d:ℤ)) {i : IndexCellNumber n}
    (hi : indexCells n i = indexSharedSixCell d w)
    (hRoot : indexEval p e d (w,false) (indexGate (indexCells n i)) = 0)
    (A V : Packed.O[X] × Packed.O[X]) (P Y : Packed.O[X]) (E : Finset (IndexCellNumber n))
    (hP : P ≠ 0) (hPQ : P*(∏ j ∈ E, indexGate (indexCells n j)) = indexPrior (indexCells n) i)
    (hY : indexPrior (indexCells n) i*Y = indexOut (indexCells n i) A)
    (hRow : indexRow A (U false (indexOriginSplit d w)) = (P*V.1,P*V.2))
    (hV : Prod.map (indexEval p e d (w,false)) (indexEval p e d (w,false)) V = (0,0))
    (hClass : ∀ j ∈ E, IsUnit (indexEval p e d (w,false) (indexGate (indexCells n j))) ∨
      indexCells n j = IndexFamily.firstEven.negCell d w) :
    indexEval p e d (w,false) Y = 0 := by
  classical
  obtain ⟨x,hx,hG⟩ := indexSharedSix_neg_lift h hd w hi hRoot
  let f := eval₂RingHom (indexRootReduce p (2*e) d) x
  have hF (B : Packed.O[X]) : indexLiftReduce p e d (f B) = indexEval p e d (w,false) B := by
    change indexLiftReduce p e d (B.eval₂ (indexRootReduce p (2*e) d) x) = _
    rw [indexLiftReduce_eval,hx]
    rfl
  let m := indexOriginSplit d w
  let H := height (indexCells n i).1 (indexCells n i).2
  let T := indexTail false m (H-m)
  have hS : (indexCells n i).1.positive = false := by rw [hi]; rfl
  obtain ⟨hk,hT⟩ := indexSharedSix_last h hd w hw hHi
  change m ≤ _ at hk
  rw [← hi] at hk hT
  change T.map (indexEval p e d (w,false)) = indexZeroBlock at hT
  have hV₁ : indexLiftReduce p e d (f V.1) = 0 := (hF _).trans (congrArg Prod.fst hV)
  have hV₂ : indexLiftReduce p e d (f V.2) = 0 := (hF _).trans (congrArg Prod.snd hV)
  have hTA : indexLiftReduce p e d (f T.a) = 0 := (hF _).trans (congrArg Block.a hT)
  have hTB : indexLiftReduce p e d (f T.b) = 0 := (hF _).trans (congrArg Block.b hT)
  have hTC : indexLiftReduce p e d (f T.c) = 0 := (hF _).trans (congrArg Block.c hT)
  have hTD : indexLiftReduce p e d (f T.d) = 0 := (hF _).trans (congrArg Block.d hT)
  have hQuot : (∏ j ∈ E, indexGate (indexCells n j))*Y =
      (indexRow V T).1+(pick (indexCells n i).1 (indexCells n i).2 : Packed.O[X])*(indexRow V T).2 := by
    apply mul_left_cancel₀ hP
    rw [← mul_assoc,hPQ,hY]
    unfold indexOut integralColumn
    rw [indexRow_choice,integralPath,hS,← Nat.add_sub_of_le hk,indexU_factor,indexRow_mul,hRow]
    simp only [indexRow]
    ring
  have hZero : f (∏ j ∈ E, indexGate (indexCells n j))*f Y = 0 := by
    rw [← map_mul,hQuot]
    simp only [indexRow,map_add,map_mul,
      indexLiftReduce_kernel_mul p e d hV₁ hTA,indexLiftReduce_kernel_mul p e d hV₁ hTB,
      indexLiftReduce_kernel_mul p e d hV₂ hTC,indexLiftReduce_kernel_mul p e d hV₂ hTD,
      add_zero,mul_zero]
  have hBand (j : IndexCellNumber n) (hj : j ∈ E) :
      IsUnit (f (indexGate (indexCells n j))) ∨ indexCells n j = IndexFamily.firstEven.negCell d w := by
    rcases hClass j hj with hu|hJ
    · exact Or.inl (indexLiftReduce_unit ((hF _).symm ▸ hu))
    · exact Or.inr hJ
  by_cases hJ : ∃ j ∈ E, indexCells n j = IndexFamily.firstEven.negCell d w
  · obtain ⟨j,hj,hjEq⟩ := hJ
    have hUnits : IsUnit (f (∏ l ∈ E.erase j, indexGate (indexCells n l))) := by
      rw [map_prod]
      apply IsUnit.prod_iff.mpr
      intro l hl
      obtain ⟨hne,hl⟩ := Finset.mem_erase.mp hl
      exact (hBand l hl).resolve_right (fun hEq => hne (indexCells_inj n (hEq.trans hjEq.symm)))
    have heq : (∏ l ∈ E.erase j, indexGate (indexCells n l))*indexGate (indexCells n j) =
        ∏ l ∈ E, indexGate (indexCells n l) := Finset.prod_erase_mul _ _ hj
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
  · have hQ : IsUnit (f (∏ l ∈ E, indexGate (indexCells n l))) := by
      rw [map_prod]
      exact IsUnit.prod_iff.mpr (fun j hj => (hBand j hj).resolve_right (fun hEq => hJ ⟨j,hj,hEq⟩))
    rw [← hF,hQ.mul_right_eq_zero.mp hZero,map_zero]


/-- The reverse origin transfer works also before the label reaches zero. -/
theorem indexSharedSix_negative_charge (h : IndexRootParameters p e d)
    (he : e=(Nat.fib d).factorization p) (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs)
    (hd : 400 < d) (w : ℤ) (hw : w%2=0) (hPhase : (w/2-(d:ℤ))%2=0)
    (hLo : w ≤ -2) {i : IndexCellNumber n} (hi : indexCells n i = indexSharedSixCell d w) :
    IndexCharged (indexCells n) i p e d (w,false) := by
  classical
  have hHi : 12*w+24 ≤ 3*(d:ℤ) := by omega
  have hRoot : indexEval p e d (w,false) (indexGate (indexCells n i)) = 0 := by
    rw [hi]
    exact indexSharedSix_root h w hw hPhase hHi
  refine ⟨hRoot,?_⟩
  intro A Y hA hY
  let k := indexTrim (-12*w)
  let J := height .oneNeg (-w/2).toNat
  let m := indexOriginSplit d w
  let E := indexEarlierHigh (indexCells n) i k
  let F := ∏ j ∈ indexEarlierLow (indexCells n) i k, indexGate (indexCells n j)
  have hF : F ≠ 0 :=
    (monic_prod_of_monic _ _ (fun j _ => monic (indexCells n j).1 (indexCells n j).2)).ne_zero
  have hs : (indexCells n i).1.positive = false := by rw [hi]; rfl
  have hcut := indexTrim_bounds (-12*w) (by omega)
  change 48*(k:ℤ) ≤ -12*w-24 ∧ -12*w < 48*((k:ℤ)+6) at hcut
  have hsplit : 3*(d:ℤ) < 12*(w+4*(m:ℤ)) := (indexOriginSplit_room hd w hHi).1
  have hk : k ≤ m := by omega
  have hFirst : (indexTail false k (m-k)).map (indexEval p e d (w,false)) = indexZeroBlock := by
    rw [indexTail_at_reverse h]
    have hz := indexOrigin_zero h hd (w+4*(k:ℤ)) false (m-k) (by omega) (by omega) (by omega)
    rw [hz]
    simp [Block.adj,indexZeroBlock]
  have hClass (j : IndexCellNumber n) (hj : j ∈ E) :
      IsUnit (indexEval p e d (w,false) (indexGate (indexCells n j))) ∨
        indexCells n j = IndexFamily.firstEven.negCell d w ∨ indexCells n j = originOneCell w := by
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_filter.mp hj
    have hspan := (indexSpan_height (indexCells n j)).1
    exact indexSharedSix_earlier h hd w hHi hi hj₁ (by omega)
  by_cases hJ : ∃ j ∈ E, indexCells n j = originOneCell w
  · obtain ⟨j,hj,hj'⟩ := hJ
    obtain ⟨hK,hdet,hPivot⟩ := indexOrigin_negative_pivot h P hp hd w false hw hLo
    change k < J at hK
    have hJ : J = (-w/2).toNat/2+2 := rfl
    have hjm : J ≤ m := by omega
    have heq : k+(J-k+(m-J))=m := by omega
    have hH : k+(J-k) = height (indexCells n j).1 (indexCells n j).2 := by
      rw [hj',Nat.add_sub_of_le hK.le]
      rfl
    have hEarlier : indexEval p e d (w,false) (indexGate (indexCells n j)) = 0 := by
      rw [hj']
      exact indexOrigin_one h w false (-w/2).toNat (by omega) false (by simp only [Bool.false_eq_true,ite_false]; omega)
    have hTail : (indexTail (indexCells n i).1.positive k (J-k+(m-J))).map
        (indexEval p e d (w,false)) = indexZeroBlock := by
      rw [hs,show J-k+(m-J)=m-k by omega]
      exact hFirst
    have hDouble : (indexGate (indexCells n j))^2 ∣
        (indexTail (indexCells n i).1.positive k (J-k)).det := by
      rw [hs,hj']
      exact hdet
    have hPivot' : ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
        ∃ a b : Fin 2, IsUnit (((indexTail (indexCells n i).1.positive k (J-k)).map
          (g.comp (indexEval p e d (w,false)))).mat a b) := by
      rw [hs]
      exact hPivot
    obtain ⟨V,hRow,hV⟩ := indexSharedOrigin_exception_row (indexCells_inj n)
      (indexCells_allowed n) i j (w,false) k (J-k) (m-J) hj hH hEarlier hTail hDouble hPivot' A hA
    change indexRow A (U (indexCells n i).1.positive (k+(J-k+(m-J)))) =
      (F*indexGate (indexCells n j)*V.1,F*indexGate (indexCells n j)*V.2) at hRow
    rw [hs,heq] at hRow
    have hPQ : F*indexGate (indexCells n j)*(∏ l ∈ E.erase j,indexGate (indexCells n l)) =
        indexPrior (indexCells n) i := by
      rw [indexEarlier_split (indexCells n) i k,mul_assoc]
      exact congrArg (F*·) (Finset.mul_prod_erase _ (fun l => indexGate (indexCells n l)) hj)
    refine indexSharedSix_negative_finish h he hd w hw hHi hi hRoot A V _ Y (E.erase j)
      (mul_ne_zero hF (monic (indexCells n j).1 (indexCells n j).2).ne_zero) hPQ hY hRow hV ?_
    intro l hl
    obtain ⟨hne,hl⟩ := Finset.mem_erase.mp hl
    rcases hClass l hl with hu|hh|hh
    · exact Or.inl hu
    · exact Or.inr hh
    · exact (hne (indexCells_inj n (hh.trans hj'.symm))).elim
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := indexEarlierLow_row (indexCells_inj n) (indexCells_allowed n) i k A hA
    have hRow : indexRow A (U (indexCells n i).1.positive k) = (F*a,F*b) := Prod.ext ha hb
    rw [hs] at hRow
    let T := indexTail false k (m-k)
    let V := indexRow (a,b) T
    have hV : Prod.map (indexEval p e d (w,false)) (indexEval p e d (w,false)) V = (0,0) :=
      indexRow_zero_of_map _ _ T hFirst
    have hRow' : indexRow A (U false m) = (F*V.1,F*V.2) := by
      rw [← Nat.add_sub_of_le hk,indexU_factor,indexRow_mul,hRow]
      change indexRow (F*a,F*b) T = _
      apply Prod.ext <;> simp only [V,indexRow] <;> ring
    refine indexSharedSix_negative_finish h he hd w hw hHi hi hRoot A V F Y E hF
      (indexEarlier_split (indexCells n) i k).symm hY hRow' hV ?_
    exact fun l hl => (hClass l hl).imp_right (fun hh => hh.resolve_right (fun hj => hJ ⟨l,hl,hj⟩))


end FibFrame.Gates
