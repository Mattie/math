module

public import IndexOriginPrefix
public import IndexEndGeometry
public import IndexTailBand

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
namespace FibFrame.Gates

variable {p e d n : ℕ}

/-- The three vanishing blocks strictly to the right of the origin row. -/
theorem indexDeepSix_tails (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (hw : w%4=0) (hHi : 12*w+24 ≤ 3*(d:ℤ)) :
    let k := indexOriginSplit d w
    let B := IndexFamily.fourth.negCell d w
    let H := height B.1 B.2
    ∃ a b c : ℕ, k+a+b+c=H ∧
      (indexTail false k a).map (indexEval p e d (w,true)) = indexZeroBlock ∧
      (indexTail false (k+a) b).map (indexEval p e d (w,true)) = indexZeroBlock ∧
      (indexTail false (k+a+b) c).map (indexEval p e d (w,true)) = indexZeroBlock := by
  dsimp only
  let k := indexOriginSplit d w
  let m₁ := indexMoreSplit (7*(d:ℤ)) w
  let m₂ := indexTailSixSplit d w
  let A := IndexFamily.firstEven.negCell d w
  let J := height A.1 A.2
  let B := IndexFamily.fourth.negCell d w
  let H := height B.1 B.2
  have hw₂ : w%2=0 := by omega
  have h₁ := indexEnd_split_bounds (7*(d:ℤ)) w (by omega)
  change _ ≤ 12*(w+4*(m₁:ℤ)) ∧ 12*(w+4*(m₁:ℤ)) ≤ _ at h₁
  have hm₂ : (m₂:ℤ)=(12*(d:ℤ)-12*w+47)/48 := by dsimp [m₂,indexTailSixSplit]; omega
  have hJ := indexSpan_height A
  rw [show A = _ from rfl,indexSpan_negCell .firstEven d w (by change 12*w<6*(d:ℤ);omega) hw₂] at hJ
  change 48*((J:ℤ)-2) ≤ 6*(d:ℤ)-12*w ∧ 6*(d:ℤ)-12*w < 48*((J:ℤ)-1) at hJ
  obtain ⟨hkm,hA⟩ := indexNeg_short_tail h (by omega) .firstEven w true hw₂
    (by change 12*w+24≤4*(d:ℤ);omega) (by change 12*w<6*(d:ℤ);omega)
  change k ≤ J at hkm
  change (indexTail false k (J-k)).map (indexEval p e d (w,true)) = indexZeroBlock at hA
  have hJ₁ : J ≤ m₁ := by omega
  have h₁₂ : m₁ ≤ m₂ := by omega
  obtain ⟨h₂,hmH,hC⟩ := indexTailSix_split_last h hd w hw (by omega)
  change 9*(d:ℤ)+24 ≤ 12*(w+4*(m₂:ℤ)) at h₂
  change m₂ ≤ H at hmH
  let a := m₁-k
  let b := m₂-m₁
  let c := H-m₂
  have ha : indexOriginSplit d w+a=m₁ := Nat.add_sub_of_le (hkm.trans hJ₁)
  have hb : m₁+b=m₂ := Nat.add_sub_of_le h₁₂
  refine ⟨a,b,c,by rw [ha,hb,Nat.add_sub_of_le hmH],?_,?_,?_⟩
  · change (indexTail false k (m₁-k)).map (indexEval p e d (w,true)) = _
    rw [show m₁-k=(J-k)+(m₁-J) by omega,indexTail_add,Block.map_mul,hA,indexBlock_zero_mul]
  · rw [ha,indexTail_at_reverse h]
    have hZero := indexTail_first_pair_zero h hd (w+4*(m₁:ℤ)) true b
      (by omega) (by dsimp [b];omega)
    rw [hZero]
    simp [Block.adj,indexZeroBlock]
  · rw [ha,hb]
    exact hC

private theorem indexDeepSix_band (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (hw : w%2=0) (m : Mode) (r : ℕ) (hr : allowed m r) (hs : m.positive=false)
    (hLo : 4*(d:ℤ)-400 ≤ indexGateCenter m r w) (hHi : indexGateCenter m r w ≤ 16*(d:ℤ)) :
    IsUnit (indexEval p e d (w,true) (poly m r)) ∨
      (m,r) = IndexFamily.firstEven.negCell d w ∨ (m,r)=IndexFamily.fourth.negCell d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hL := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd) (hc ▸ hLo)
      (show _ ≤ 16*(d:ℤ)+400 from by omega)
    cases m <;> try contradiction
    case sixNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      have hR : (r:ℤ)=l*d-3*w := by
        apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide)
        linear_combination hlr
      rcases (show l=1 ∨ (l=2 ∨ l=3) ∨ l=4 by omega) with rfl|hh|rfl
      · exact Or.inl (indexExclude_sixNeg_first h w true r hr (by simpa only [one_mul] using hR))
      · exact Or.inl (indexTail_six_unit h w l r hr hR hh hw)
      · right; right
        refine Prod.ext rfl ?_
        change r = (4*(d:ℤ)-3*w).toNat
        omega
    case eightNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      have hR : (r:ℤ)=l*d-4*w := by
        apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide)
        linear_combination hlr
      rcases (show l=2 ∨ l=3 ∨ l=4 ∨ l=5 by omega) with rfl|hh
      · right; left
        refine Prod.ext rfl ?_
        change r=(2*(d:ℤ)-4*w).toNat
        omega
      · exact Or.inl (indexTail_eight_unit h w l true r hr hR hh)
    case oneNeg => norm_num [Mode.slope] at hL; omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

theorem indexDeepSix_earlier (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (hw : w%4=0) (hHi : 12*w+24 ≤ 3*(d:ℤ))
    {i j : IndexCellNumber n} (hi : indexCells n i = IndexFamily.fourth.negCell d w)
    (hj : j ∈ indexEarlierHigh (indexCells n) i (indexOriginSplit d w)) :
    IsUnit (indexEval p e d (w,true) (indexGate (indexCells n j))) ∨
      indexCells n j = IndexFamily.firstEven.negCell d w := by
  obtain ⟨hJ,hHeight⟩ := Finset.mem_filter.mp hj
  obtain ⟨hji,hs⟩ := (Finset.mem_filter.mp hJ).2
  rw [hi,IndexFamily.negCell_sign] at hs
  have hspan := indexSpan_earlier n hJ
  rw [hi,indexSpan_negCell .fourth d w (by change 12*w<16*(d:ℤ);omega) hw] at hspan
  have hc := indexGateCenter_eq_span (indexCells n j) w
  simp only [hs,Bool.false_eq_true,ite_false] at hc
  have htrim := indexTrim_bounds (4*(d:ℤ)-12*w) (by omega)
  change 48*(indexOriginSplit d w:ℤ) ≤ _ ∧ _ < 48*((indexOriginSplit d w:ℤ)+6) at htrim
  have hDepth := (indexSpan_height (indexCells n j)).1
  rcases indexDeepSix_band h hd w (by omega) _ _ (indexCells_allowed n j) hs (by omega)
      (by change _ ≤ 16*(d:ℤ)-12*w at hspan; omega) with hu|he|he
  · exact Or.inl hu
  · exact Or.inr he
  · exact (hji.ne (indexCells_inj n (he.trans hi.symm))).elim

end FibFrame.Gates
