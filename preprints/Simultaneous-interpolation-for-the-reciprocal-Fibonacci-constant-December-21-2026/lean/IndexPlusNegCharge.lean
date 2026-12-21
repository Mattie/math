module

public import IndexPlusCredit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates
open Packed

variable {p e d n : ℕ}

def indexPlusNegRem (d : ℕ) (w : ℤ) : ℤ := 6*d-4*w

def indexPlusNegCell (d : ℕ) (w : ℤ) : Cell :=
  (.eightNeg,(indexPlusNegRem d w).toNat)

def indexPlusNegPhase (w : ℤ) (s : Bool) : Prop :=
  w%2=0 ∧ (w%4=2 ∨ s=false)

theorem indexPlusNegRem_pos (d : ℕ) (w : ℤ) (h : 12*w < 18*(d:ℤ)) :
    0 < indexPlusNegRem d w := by unfold indexPlusNegRem; omega

theorem indexPlusNegCell_allowed (d : ℕ) (w : ℤ) (h : 12*w < 18*(d:ℤ)) :
    allowed (indexPlusNegCell d w).1 (indexPlusNegCell d w).2 := by
  have hR := indexPlusNegRem_pos d w h
  change 0 < (indexPlusNegRem d w).toNat ∧ 2 ∣ (indexPlusNegRem d w).toNat
  unfold indexPlusNegRem at *
  omega

theorem indexPlusNegCell_span (d : ℕ) (w : ℤ) (h : 12*w < 18*(d:ℤ)) :
    indexSpan (indexPlusNegCell d w) = 18*(d:ℤ)-12*w := by
  simp only [indexSpan,indexPlusNegCell,Mode.slope,Nat.reduceDiv,Nat.cast_ofNat]
  rw [Int.toNat_of_nonneg (indexPlusNegRem_pos d w h).le]
  unfold indexPlusNegRem
  ring

theorem indexPlusNeg_exclude_six (h : IndexRootParameters p e d) (w : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .sixNeg r) (hw : indexPlusNegPhase w s) (hR : (r:ℤ) = 4*d-3*w) :
    IsUnit (indexEval p e d (w,s) (poly .sixNeg r)) := by
  have h₄ : 4 ∣ r := hr.2
  have hw₄ : w%4=0 := by omega
  have hs : s=false := hw.2.resolve_left (by omega)
  subst s
  apply indexEval_unit_of_parent_power w false hr 1
  rw [indexParentEval h]
  simp only [pow_one,indexParentDegree,Mode.slope,split,minus,Bool.false_eq_true,ite_false,
    Mode.positive,Nat.reduceMul,Nat.reduceDiv,add_zero]
  rw [indexPoint_power (j:=3*(w/2)) _ _ _ (by omega)]
  simp only [Bool.not_false,Bool.true_and,show decide (Odd 3) = true by decide]
  rw [indexZPower_signed h]
  simp only [ite_true]
  apply indexZPower_sub_unit h
  have hd := h.d_pos
  apply indexNoRankBetween d 0 _ (by omega) <;> omega

theorem indexPlusNeg_tail (h : IndexRootParameters p e d) (hd : 200 ≤ d)
    (w : ℤ) (s : Bool) (_hw : indexPlusNegPhase w s)
    (hl : 12*w+24 ≤ 15*(d:ℤ)) (hr : 12*w < 18*(d:ℤ)) :
    let H := height .eightNeg (indexPlusNegCell d w).2
    let k := indexTrim (15*(d:ℤ)-12*w)
    k ≤ H ∧ (indexTail false k (H-k)).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let H := height .eightNeg (indexPlusNegCell d w).2
  let k := indexTrim (15*(d:ℤ)-12*w)
  have hS := indexSpan_height (indexPlusNegCell d w)
  rw [indexPlusNegCell_span d w hr] at hS
  change 48*((H:ℤ)-2) ≤ 18*(d:ℤ)-12*w ∧
    18*(d:ℤ)-12*w < 48*((H:ℤ)-1) at hS
  have hK := indexTrim_bounds (15*(d:ℤ)-12*w) (by omega)
  have hKH : k ≤ H := by dsimp [k]; omega
  refine ⟨hKH,?_⟩
  change (indexTail false k (H-k)).map _ = _
  rw [indexTail_at_reverse h]
  let w₀ := w+4*(k:ℤ)
  have h₀ : 12*w₀+24 ≤ IndexFamily.fourth.left*d := by
    change 12*w₀+24 ≤ 15*(d:ℤ)
    dsimp [w₀,k]
    omega
  have h₁ : IndexFamily.fourth.right*d+24 ≤ 12*(w₀+4*((H-k:ℕ):ℤ)) := by
    change 16*(d:ℤ)+24 ≤ 12*(w₀+4*((H-k:ℕ):ℤ))
    dsimp [w₀,k]
    omega
  -- The fourth crossing itself has no parity restriction.
  let K := (5*(d:ℤ)-4*w₀-2)/16
  have hK₀ : 0 ≤ K := by dsimp [K] at *; omega
  let l := K.toNat
  have hl₀ : (l:ℤ)=K := Int.toNat_of_nonneg hK₀
  let W := w₀+4*(l:ℤ)
  have hj : 2 ≤ 5*(d:ℤ)-4*W ∧ 5*(d:ℤ)-4*W ≤ 17 := by dsimp [W,K] at *; omega
  have hi : 1 ≤ 4*(d:ℤ)-3*W := by omega
  let i := (4*(d:ℤ)-3*W).toNat
  let j := (5*(d:ℤ)-4*W).toNat
  have hia : (i:ℤ)=4*d-3*W := Int.toNat_of_nonneg (by omega)
  have hja : (j:ℤ)=5*d-4*W := Int.toNat_of_nonneg (by omega)
  let r := (i+11)/12
  have hlen : l+r ≤ H-k := by
    change 16*(d:ℤ)+24 ≤ 12*(w₀+4*((H-k:ℕ):ℤ)) at h₁
    dsimp [W,r] at *
    omega
  have hPair : IndexPairWitness d W r :=
    .fourth i j ⟨by omega,by dsimp [r]; omega,by dsimp [r]; omega⟩
      ⟨by omega,by omega,by dsimp [r]; omega⟩ hia hja
  have hZ := indexRootProduct_slice h (by omega) w₀ s l r (H-k) hlen hPair
  change (indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w₀ s) (H-k)).adj =
    indexZeroBlock
  rw [hZ]
  simp [indexZeroBlock,Block.adj]

theorem indexPlusNeg_band (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : indexPlusNegPhase w s) (m : Mode) (r : ℕ)
    (hr : allowed m r) (hp : m.positive = false)
    (hl : 15*(d:ℤ)-400 ≤ indexGateCenter m r w)
    (hu : indexGateCenter m r w ≤ 18*(d:ℤ)+400) :
    IsUnit (indexEval p e d (w,s) (poly m r)) ∨ (m,r) = indexPlusNegCell d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hL := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd) (hc ▸ hl) (hc ▸ hu)
    have hR := hr.1
    cases m <;> try contradiction
    case sixNeg =>
      have hll : l = 4 := by norm_num [Mode.slope] at hL; omega
      subst l
      exact Or.inl (indexPlusNeg_exclude_six h w s r hr hw (by
        norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr
        omega))
    case eightNeg =>
      have hll : l = 5 ∨ l = 6 := by norm_num [Mode.slope] at hL; omega
      rcases hll with rfl|rfl
      · exact Or.inl (indexExclude_eightNeg h w 5 s r hr (Or.inl rfl) (by
          norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr
          omega))
      · right
        refine Prod.ext rfl ?_
        change r = (indexPlusNegRem d w).toNat
        norm_num [indexGateNumerator,Mode.slope,Mode.positive,indexPlusNegRem] at hlr ⊢
        omega
    case oneNeg =>
      exfalso
      norm_num [Mode.slope] at hL
      omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

def indexPlusNegWindowLo (n d : ℕ) : ℝ := (18:ℝ)*d/12-2*(Mode.eightNeg.cutoff:ℝ)*n
def indexPlusNegWindowHi (d : ℕ) : ℝ := (15:ℝ)*d/12-2

theorem indexPlusNegWindow_room (d : ℕ) (w : ℤ)
    (hhi : (w:ℝ) ≤ indexPlusNegWindowHi d) : 12*w+24 ≤ 15*(d:ℤ) := by
  have h : 12*(w:ℝ)+24 ≤ 15*(d:ℝ) := by
    unfold indexPlusNegWindowHi at hhi
    linarith only [hhi]
  exact_mod_cast h

theorem indexPlusNegCell_mem (n d : ℕ) (w : ℤ) (hd : 0 < d)
    (hlo : indexPlusNegWindowLo n d ≤ (w:ℝ)) (hhi : (w:ℝ) ≤ indexPlusNegWindowHi d) :
    indexPlusNegCell d w ∈ cells n := by
  have hR := indexPlusNegWindow_room d w hhi
  have hr : 12*w < 18*(d:ℤ) := by omega
  refine mem_cells_real.mpr ⟨indexPlusNegCell_allowed d w hr,?_⟩
  have he := indexPlusNegCell_span d w hr
  have hh : 3*((indexPlusNegCell d w).2:ℝ) = 18*(d:ℝ)-12*(w:ℝ) := by
    simp only [indexSpan,indexPlusNegCell,Mode.slope,Nat.reduceDiv,Nat.cast_ofNat] at he
    exact_mod_cast he
  change ((indexPlusNegCell d w).2:ℝ) ≤ 8*(Mode.eightNeg.cutoff:ℝ)*n
  unfold indexPlusNegWindowLo at hlo
  linarith only [hh,hlo]

theorem indexPlusNeg_earlier_unit (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : indexPlusNegPhase w s)
    (hhi : (w:ℝ) ≤ indexPlusNegWindowHi d)
    {i j : IndexCellNumber n} (hi : indexCells n i = indexPlusNegCell d w)
    (hj : j ∈ indexEarlierHigh (indexCells n) i (indexTrim (15*(d:ℤ)-12*w))) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) := by
  have hR := indexPlusNegWindow_room d w hhi
  have hr : 12*w < 18*(d:ℤ) := by omega
  have hj₀ := (Finset.mem_filter.mp hj).1
  have hjH := (Finset.mem_filter.mp hj).2
  have hjs := (Finset.mem_filter.mp hj₀).2.1
  have hsign := (Finset.mem_filter.mp hj₀).2.2
  rw [hi] at hsign
  change (indexCells n j).1.positive = false at hsign
  have hv := indexSpan_earlier n hj₀
  rw [hi,indexPlusNegCell_span d w hr] at hv
  have hC := indexGateCenter_eq_span (indexCells n j) w
  simp only [hsign,Bool.false_eq_true,ite_false] at hC
  have hT := (indexTrim_bounds (15*(d:ℤ)-12*w) (by omega)).2
  have hHeight := (indexSpan_height (indexCells n j)).1
  rcases indexPlusNeg_band h hd w s hw _ _ (indexCells_allowed n j) hsign
      (by omega) (by omega) with hU|he
  · exact hU
  · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim

theorem indexPlusNeg_charge (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : indexPlusNegPhase w s) (hhi : (w:ℝ) ≤ indexPlusNegWindowHi d)
    (i : IndexCellNumber n) (hi : indexCells n i = indexPlusNegCell d w) :
    IndexCharged (indexCells n) i p e d (w,s) := by
  have hR := indexPlusNegWindow_room d w hhi
  have hr : 12*w < 18*(d:ℤ) := by omega
  let H := height (indexCells n i).1 (indexCells n i).2
  let k := indexTrim (15*(d:ℤ)-12*w)
  obtain ⟨hk,hTail⟩ := indexPlusNeg_tail h (by omega) w s hw hR hr
  have hK : k ≤ H := by change k ≤ height (indexCells n i).1 (indexCells n i).2; rw [hi]; exact hk
  have hRoot : indexEval p e d (w,s) (indexGate (indexCells n i)) = 0 := by
    rw [hi]
    exact indexCharge_eightNeg h w s _ (indexPlusNegCell_allowed d w hr).1
      (Or.inr (Int.toNat_of_nonneg (indexPlusNegRem_pos d w hr).le))
  refine indexGate_charge_short (indexCells_inj n) (indexCells_allowed n)
    i (w,s) k (H-k) (Nat.add_sub_of_le hK) hRoot ?_ ?_
  · change (indexTail (indexCells n i).1.positive k
      (height (indexCells n i).1 (indexCells n i).2-k)).map _ = _
    rw [hi]
    exact hTail
  · exact fun _ hj => indexPlusNeg_earlier_unit h hd w s hw hhi hi hj

end FibFrame.Gates
