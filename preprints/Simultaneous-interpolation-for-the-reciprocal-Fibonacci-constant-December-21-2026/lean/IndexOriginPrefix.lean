module

public import IndexSharedPeriodOriginRow
public import IndexPlusMiddleCharge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {p e d n : ℕ}

private theorem indexOrigin_positive_row (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=0)
    (hLo : 2 ≤ w) (hHi : 12*w+24 ≤ 3*(d:ℤ))
    (hCap : (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n) {i : IndexCellNumber n}
    (hi : (indexCells n i).1.positive = false)
    (A : Packed.O[X] × Packed.O[X])
    (hA : ∀ j : IndexCellNumber n, j < i → indexOutput (indexCells n) A j = 0) :
    Prod.map (indexEval p e d (w,s)) (indexEval p e d (w,s))
      (indexRow A (U false (indexOriginSplit d w))) = (0,0) := by
  let m := indexOriginSplit d w
  let B := originPosCell w
  let f := indexEval p e d (w,s)
  let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) m
  have hBm := indexOrigin_positive_mem n w hLo hw hCap
  let j := (indexOrder n).symm ⟨_,hBm⟩
  have hj : indexCells n j = B := congrArg Subtype.val ((indexOrder n).apply_symm_apply _)
  have hji := indexCells_positive_first n (i:=j) (by rw [hj]; rfl) hi
  have hRoot : f (indexGate B) = 0 :=
    indexOrigin_one h w s (w/2).toNat (by omega) true (by simp only [ite_true]; omega)
  have hRow : indexRow (Prod.map f f A) ((integralPath B.1 B.2).map f) = (0,0) := by
    have hh := indexRow_vanish_of_output (indexCells_allowed n j) (AdjoinRoot.mk_eq_zero.mp (hA j hji))
    rw [hj] at hh
    rw [← indexRow_map]
    exact Prod.ext
      (by simpa [show f (poly B.1 B.2) = 0 from hRoot] using map_dvd f hh.1)
      (by simpa [show f (poly B.1 B.2) = 0 from hRoot] using map_dvd f hh.2)
  have hCross : M.mul ((integralPath B.1 B.2).map f) = indexZeroBlock :=
    indexOrigin_middle_zero h hd w s hw hLo hHi
  suffices hz : ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
      indexRow (Prod.map (g.comp f) (g.comp f) A) ((U false m).map (g.comp f)) = (0,0) by
    have hx (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S) :=
      (indexRow_map (g.comp f) A (U false m)).trans (hz S g)
    exact Prod.ext (indexEqZero_of_locals _ (fun S _ _ g => congrArg Prod.fst (hx S g)))
      (indexEqZero_of_locals _ (fun S _ _ g => congrArg Prod.snd (hx S g)))
  intro S _ _ g
  let F := g.comp f
  have hAdj : (U false m).map F = (M.map g).adj := by
    rw [← Block.map_map,show f = indexEval p e d (w,s) from rfl,indexReverse_at h,Block.map_adj]
  have hc : (M.map g).mul ((integralPath B.1 B.2).map F) = indexZeroBlock := by
    rw [← Block.map_map,← Block.map_mul,hCross]
    simp [indexZeroBlock,Block.map]
  have ha : indexRow (Prod.map F F A) ((integralPath B.1 B.2).map F) = (0,0) := by
    rw [← Block.map_map]
    change indexRow (Prod.map g g (Prod.map f f A)) (((integralPath B.1 B.2).map f).map g) = _
    rw [← indexRow_map,hRow]
    simp
  obtain ⟨l,k,hu⟩ := indexOrigin_positive_pivot h P hp hd w s hw hLo hHi S g
  rw [hAdj]
  exact indexMiddle_charge _ _ _ l k hu hc ha

private theorem indexOrigin_prefix_class (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hHi : 12*w+24 ≤ 3*(d:ℤ))
    {i j : IndexCellNumber n} (hi : (indexCells n i).1.positive = false)
    (hj : j ∈ indexEarlierLow (indexCells n) i (indexOriginSplit d w))
    (hLo : -400 ≤ 12*w+indexSpan (indexCells n j)) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) ∨
      indexCells n j = originOneCell w := by
  let m := indexOriginSplit d w
  obtain ⟨hJ,hH⟩ := Finset.mem_filter.mp hj
  have hjs := (Finset.mem_filter.mp hJ).2.2.trans hi
  have hc := indexGateCenter_eq_span (indexCells n j) w
  simp only [hjs,Bool.false_eq_true,ite_false] at hc
  have hspan := indexSpan_height (indexCells n j)
  have hm := indexTrim_bounds (4*(d:ℤ)-12*w) (by omega)
  change 48*(m:ℤ) ≤ _ ∧ _ < 48*((m:ℤ)+6) at hm
  rcases indexOrigin_band h hd w s _ _ (indexCells_allowed n j) hjs
    (by omega) (by omega) with hu|h8|h1
  · exact Or.inl hu
  · change indexCells n j = _ at h8
    have hSP : indexSpan (indexCells n j) = 6*(d:ℤ)-12*w := by
      rw [h8,indexSpan_negCell .firstEven d w (by change 12*w < 6*(d:ℤ); omega) hw]; rfl
    rw [hSP] at hspan
    omega
  · exact Or.inr h1

/-- After the earlier prefix has been divided out, the row past the origin
still vanishes at the specified primary root. -/
theorem indexOrigin_prefix_row (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=0)
    (hLo : w ≤ -2 ∨ 2 ≤ w) (hHi : 12*w+24 ≤ 3*(d:ℤ))
    (hCap : (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : (indexCells n i).1.positive = false)
    (A : Packed.O[X] × Packed.O[X])
    (hA : ∀ j : IndexCellNumber n, j < i → indexOutput (indexCells n) A j = 0)
    (V : Packed.O[X] × Packed.O[X])
    (hV : let F := ∏ j ∈ indexEarlierLow (indexCells n) i (indexOriginSplit d w), indexGate (indexCells n j)
          indexRow A (U false (indexOriginSplit d w)) = (F*V.1,F*V.2)) :
    Prod.map (indexEval p e d (w,s)) (indexEval p e d (w,s)) V = (0,0) := by
  classical
  let f := indexEval p e d (w,s)
  let m := indexOriginSplit d w
  let S := indexEarlierLow (indexCells n) i m
  let F := ∏ j ∈ S, indexGate (indexCells n j)
  change indexRow A (U false m) = (F*V.1,F*V.2) at hV
  have cancel (D Q : Packed.O[X]) (W : Packed.O[X] × Packed.O[X])
      (hD : D ≠ 0) (hF : F = D*Q) (hQ : IsUnit (f Q))
      (hW : indexRow A (U false m) = (D*W.1,D*W.2)) (hZ : Prod.map f f W = (0,0)) :
      Prod.map f f V = (0,0) := by
    have hA₁ : F*V.1=D*W.1 := congrArg Prod.fst (hV.symm.trans hW)
    have hA₂ : F*V.2=D*W.2 := congrArg Prod.snd (hV.symm.trans hW)
    rw [hF,mul_assoc] at hA₁ hA₂
    have h₁ := congrArg f (mul_left_cancel₀ hD hA₁)
    have h₂ := congrArg f (mul_left_cancel₀ hD hA₂)
    rw [map_mul,show f W.1=0 from congrArg Prod.fst hZ] at h₁
    rw [map_mul,show f W.2=0 from congrArg Prod.snd hZ] at h₂
    exact Prod.ext (hQ.mul_right_eq_zero.mp h₁) (hQ.mul_right_eq_zero.mp h₂)
  rcases hLo with hNeg|hPos
  · let k := indexTrim (-12*w)
    let R := indexEarlierLow (indexCells n) i k
    let E := S \ R
    let B := ∏ j ∈ R, indexGate (indexCells n j)
    have hB : B ≠ 0 :=
      (monic_prod_of_monic _ _ (fun j _ => monic (indexCells n j).1 (indexCells n j).2)).ne_zero
    have hK := indexTrim_bounds (-12*w) (by omega)
    change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hK
    have hm := (indexOriginSplit_room hd w hHi).1
    change 3*(d:ℤ) < 12*(w+4*(m:ℤ)) at hm
    have hkm : k ≤ m := by omega
    have hRS : R ⊆ S := by
      intro j hj
      obtain ⟨hj,hjH⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj,hjH.trans hkm⟩
    have hPart : S = R ∪ E := by
      ext j
      constructor
      · intro hj
        by_cases hR : j ∈ R
        · exact Finset.mem_union.mpr (Or.inl hR)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hj,hR⟩))
      · intro hj
        exact (Finset.mem_union.mp hj).elim (hRS ·) (fun he => (Finset.mem_sdiff.mp he).1)
    have hDis : Disjoint R E := Finset.disjoint_left.mpr (fun _ hr he => (Finset.mem_sdiff.mp he).2 hr)
    have hF : F=B*(∏ j ∈ E,indexGate (indexCells n j)) := by
      unfold F B
      rw [hPart,Finset.prod_union hDis]
    have hClass (j : IndexCellNumber n) (hj : j ∈ E) :
        IsUnit (f (indexGate (indexCells n j))) ∨ indexCells n j = originOneCell w := by
      obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
      have hJ := (Finset.mem_filter.mp hj).1
      have hh : k < height (indexCells n j).1 (indexCells n j).2 :=
        lt_of_not_ge (fun hle => hn (Finset.mem_filter.mpr ⟨hJ,hle⟩))
      have hspan := (indexSpan_height (indexCells n j)).1
      exact indexOrigin_prefix_class h hd w s hw hHi hi hj (by omega)
    have hTail : (indexTail false k (m-k)).map f = indexZeroBlock := by
      rw [show f = indexEval p e d (w,s) from rfl,indexTail_at_reverse h]
      rw [indexOrigin_zero h hd (w+4*(k:ℤ)) s (m-k) (by omega) (by omega) (by omega)]
      simp [Block.adj,indexZeroBlock]
    by_cases hJ : ∃ j ∈ E, indexCells n j = originOneCell w
    · obtain ⟨j,hj,hjEq⟩ := hJ
      obtain ⟨hjS,hjR⟩ := Finset.mem_sdiff.mp hj
      have hJ0 := (Finset.mem_filter.mp hjS).1
      have hhigh : j ∈ indexEarlierHigh (indexCells n) i k := by
        apply Finset.mem_filter.mpr
        exact ⟨hJ0,lt_of_not_ge (fun hl => hjR (Finset.mem_filter.mpr ⟨hJ0,hl⟩))⟩
      let J := height .oneNeg (-w/2).toNat
      obtain ⟨hKJ,hdet,hPivot⟩ := indexOrigin_negative_pivot h P hp hd w s hw hNeg
      change k < J at hKJ
      have hJm : J ≤ m := by
        have hh := (Finset.mem_filter.mp hjS).2
        rw [hjEq] at hh
        exact hh
      have hSum : k+(J-k+(m-J))=m := by omega
      have hHJ : k+(J-k) = height (indexCells n j).1 (indexCells n j).2 := by
        rw [hjEq,Nat.add_sub_of_le hKJ.le]
        rfl
      have hRoot : f (indexGate (indexCells n j)) = 0 := by
        rw [hjEq]
        exact indexOrigin_one h w s (-w/2).toNat (by omega) false (by simp only [Bool.false_eq_true,ite_false];omega)
      have hT : (indexTail (indexCells n i).1.positive k (J-k+(m-J))).map f = indexZeroBlock := by
        rw [hi,show J-k+(m-J)=m-k by omega]
        exact hTail
      have hDet : (indexGate (indexCells n j))^2 ∣
          (indexTail (indexCells n i).1.positive k (J-k)).det := by rw [hi,hjEq]; exact hdet
      have hPivot' : ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
          ∃ a b : Fin 2, IsUnit (((indexTail (indexCells n i).1.positive k (J-k)).map
            (g.comp f)).mat a b) := by rw [hi]; exact hPivot
      obtain ⟨W,hW,hZ⟩ := indexSharedOrigin_exception_row (indexCells_inj n) (indexCells_allowed n)
        i j (w,s) k (J-k) (m-J) hhigh hHJ hRoot hT hDet hPivot' A hA
      rw [hi,hSum] at hW
      let H := indexGate (indexCells n j)
      let Q := ∏ l ∈ E.erase j, indexGate (indexCells n l)
      have hh : F = (B*H)*Q := by
        rw [hF,mul_assoc]
        exact congrArg (B*·) (Finset.mul_prod_erase _ (fun l => indexGate (indexCells n l)) hj).symm
      apply cancel (B*H) Q W (mul_ne_zero hB (monic (indexCells n j).1 (indexCells n j).2).ne_zero)
        hh _ hW hZ
      rw [show Q = _ from rfl,map_prod]
      apply IsUnit.prod_iff.mpr
      intro l hl
      obtain ⟨hne,hE⟩ := Finset.mem_erase.mp hl
      exact (hClass l hE).resolve_right (fun he => hne (indexCells_inj n (he.trans hjEq.symm)))
    · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := indexEarlierLow_row (indexCells_inj n) (indexCells_allowed n) i k A hA
      have hRow : indexRow A (U (indexCells n i).1.positive k) = (B*a,B*b) := Prod.ext ha hb
      rw [hi] at hRow
      let T := indexTail false k (m-k)
      let W := indexRow (a,b) T
      have hW : indexRow A (U false m) = (B*W.1,B*W.2) := by
        rw [← Nat.add_sub_of_le hkm,indexU_factor,indexRow_mul,hRow]
        change indexRow (B*a,B*b) T = _
        apply Prod.ext <;> simp only [W,indexRow] <;> ring
      have hZ : Prod.map f f W = (0,0) := indexRow_zero_of_map _ _ T hTail
      apply cancel B _ W hB hF _ hW hZ
      rw [map_prod]
      exact IsUnit.prod_iff.mpr (fun j hj => (hClass j hj).resolve_right (fun he => hJ ⟨j,hj,he⟩))
  · have hZ := indexOrigin_positive_row h P hp hd w s hw hPos hHi hCap hi A hA
    apply cancel 1 F (indexRow A (U false m)) one_ne_zero (one_mul F).symm _ _ hZ
    · rw [show F = _ from rfl,map_prod]
      apply IsUnit.prod_iff.mpr
      intro j hj
      have hspan : 0 ≤ indexSpan (indexCells n j) := by unfold indexSpan; positivity
      rcases indexOrigin_prefix_class h hd w s hw hHi hi hj (by omega) with hu|hjEq
      · exact hu
      · have hh := (indexCells_allowed n j).1
        rw [hjEq] at hh
        change 0 < (-w/2).toNat at hh
        omega
    · simp


end FibFrame.Gates
