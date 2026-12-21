module

public import IndexFrontTwoCharge
public import IndexSquareStep
public import IndexLiftSquare

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame
open Packed

variable {p e d : ℕ}

private theorem indexFrontSecond_step (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (r i j : ℕ)
    (hi : 1 ≤ i ∧ i ≤ 12*r ∧ 12*r ≤ i+11)
    (hj : 2 ≤ j ∧ j ≤ 17 ∧ j ≤ 16*r+1)
    (hia : (i:ℤ)=5*d-3*w) (hja : (j:ℤ)=6*d-4*w) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) r = indexZeroBlock := by
  let T := IndexRootRing p e d
  let f := indexRootReduce p e d
  let x := indexRootPoint p e d w s
  let z := indexRootZ p e d
  let B := indexGateProduct f x r
  have hD (u : ℕ) (h₁ : 0 < u) (h₂ : u ≤ 14*r) : ¬ (2*(d:ℤ)) ∣ 7*w+2*u := by
    apply indexNoRankBetween d 5 _ (by omega) <;> omega
  have hC (u : ℤ) (h₁ : (j:ℤ)-2*r ≤ u) (h₂ : u < j) : ¬ (2*(d:ℤ)) ∣ 7*w+2*u := by
    apply indexNoRankBetween d 5 _ (by omega) <;> omega
  have hG (k : ℕ) (hk : k<r) :
      d < w+4*(k:ℤ) ∧ w+4*(k:ℤ)+5 < 2*d := by omega
  have hl (S : Type) [CommRing S] [IsLocalRing S] (g : T →+* S) :
      B.map g = indexZeroBlock := by
    rw [show B = indexGateProduct f x r from rfl,indexGateProduct_map]
    let res := IsLocalRing.residue S
    let gx := x.map g.toMonoidHom
    let gz := z.map g.toMonoidHom
    have hg5 : IsUnit ((g.comp f) 5) := by
      change IsUnit (g (f 5))
      rw [map_ofNat,map_ofNat]
      exact indexRoot_map_unit h g h.prime_five
    change indexGateProduct (g.comp f) (gx:S) r = indexZeroBlock
    rw [indexGateProduct_shift (g.comp f) hg5 gx r]
    apply indexPrimitiveCrossing (g.comp f) hg5 res gx gz d r i j w ⟨hi.1,hi.2.1⟩ ⟨hj.1,hj.2.2⟩
    · exact indexRoot_order_map h g
    · exact indexRoot_order_map h (res.comp g)
    · rw [show gz = z.map g.toMonoidHom from rfl,← map_pow,h.z_neg]
      apply Units.ext
      simp
    · change g (f Packed.q) = (g (z:T))^2
      rw [h.z_coeff,map_pow]
    · change (x.map g.toMonoidHom)^(2:ℤ) = (z.map g.toMonoidHom)^(-w)
      rw [← map_zpow,← map_zpow,indexRootPoint_sq]
    · exact ⟨5,by linear_combination 2*hia⟩
    · exact ⟨6,by linear_combination 2*hja⟩
    · exact hD
    · exact hC
    · intro k hk
      exact indexGExclusions (by omega) (Or.inr (hG k hk))
  change B = indexZeroBlock
  apply Block.ext_parts
  · exact indexEqZero_of_locals B.a (fun S _ _ g => congrArg Block.a (hl S g))
  · exact indexEqZero_of_locals B.b (fun S _ _ g => congrArg Block.b (hl S g))
  · exact indexEqZero_of_locals B.c (fun S _ _ g => congrArg Block.c (hl S g))
  · exact indexEqZero_of_locals B.d (fun S _ _ g => congrArg Block.d (hl S g))

theorem indexFrontSecond_pair (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (H : ℕ)
    (hLo : 12*w+24 ≤ 18*(d:ℤ)) (hHi : 20*(d:ℤ)+24 ≤ 12*(w+4*(H:ℤ))) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) H = indexZeroBlock := by
  let K := (6*(d:ℤ)-4*w-2)/16
  have hK : 0 ≤ K := by dsimp [K]; omega
  let l := K.toNat
  have hl : (l:ℤ)=K := Int.toNat_of_nonneg hK
  let W := w+4*(l:ℤ)
  have hJ : 2 ≤ 6*(d:ℤ)-4*W ∧ 6*(d:ℤ)-4*W ≤ 17 := by dsimp [W,K] at *; omega
  have hI : 1 ≤ 5*(d:ℤ)-3*W := by omega
  let i := (5*(d:ℤ)-3*W).toNat
  let j := (6*(d:ℤ)-4*W).toNat
  have hia : (i:ℤ)=5*d-3*W := Int.toNat_of_nonneg (by omega)
  have hja : (j:ℤ)=6*d-4*W := Int.toNat_of_nonneg (by omega)
  let r := (i+11)/12
  have hlen : l+r ≤ H := by dsimp [W,r] at *; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hlen
  rw [indexRootProduct_add h,indexRootProduct_add h w s l r,
    indexFrontSecond_step h hd W s r i j ⟨by omega,by dsimp [r]; omega,by dsimp [r]; omega⟩
      ⟨by omega,by omega,by dsimp [r]; omega⟩ hia hja,
    indexBlock_zero_mul,indexBlock_mul_zero]

namespace Gates

variable {n : ℕ}

def indexFrontDoubleWindowLo (n d : ℕ) : ℝ := (20:ℝ)*d/12+2*(Mode.sixPos.cutoff:ℝ)*n+2
def indexFrontDoubleSplit (d : ℕ) (w : ℤ) : ℕ := ((12*w-17*d+47)/48).toNat

theorem indexFrontDouble_room (n d : ℕ) (w : ℤ)
    (hLo : indexFrontDoubleWindowLo n d ≤ (w:ℝ)) : 20*(d:ℤ)+24 ≤ 12*w := by
  have hB : 0 ≤ (Mode.sixPos.cutoff:ℝ)*n :=
    mul_nonneg (cutoff_range _).1.le (Nat.cast_nonneg n)
  have hh : 20*(d:ℝ)+24 ≤ 12*(w:ℝ) := by unfold indexFrontDoubleWindowLo at hLo; linarith only [hLo,hB]
  exact_mod_cast hh

theorem indexFrontDouble_tails (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hHi : 20*(d:ℤ)+24 ≤ 12*w) :
    let k := indexTrim (12*w-20*d)
    let m := indexFrontDoubleSplit d w
    let H := height (indexFrontTwoCell d w).1 (indexFrontTwoCell d w).2
    k ≤ m ∧ m ≤ H ∧
    (indexTail true k (m-k)).map (indexEval p e d (w,s)) = indexZeroBlock ∧
    (indexTail true m (H-m)).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let k := indexTrim (12*w-20*d)
  let m := indexFrontDoubleSplit d w
  let H := height (indexFrontTwoCell d w).1 (indexFrontTwoCell d w).2
  have hS := indexSpan_height (indexFrontTwoCell d w)
  rw [indexFrontTwo_span d w (by omega)] at hS
  change 48*((H:ℤ)-2) ≤ _ ∧ _ < 48*((H:ℤ)-1) at hS
  have hK := indexTrim_bounds (12*w-20*d) (by omega)
  change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hK
  have hm0 : 0 ≤ (12*w-17*(d:ℤ)+47)/48 := by omega
  have hm : (m:ℤ) = (12*w-17*(d:ℤ)+47)/48 := Int.toNat_of_nonneg hm0
  have hk : k ≤ m := by omega
  have hM : m ≤ H := by omega
  refine ⟨hk,hM,?_,?_⟩
  · rw [indexTail_at_forward h,Nat.add_sub_of_le hk]
    apply indexFrontSecond_pair h hd _ s (m-k) <;> omega
  · rw [indexTail_at_forward h,Nat.add_sub_of_le hM]
    apply indexFrontTwo_fourth h hd _ s (H-m) <;> omega

set_option maxHeartbeats 700000 in
theorem indexFront_two_double (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hLo : indexFrontDoubleWindowLo n d ≤ (w:ℝ))
    (i : IndexCellNumber n) (hi : indexCells n i = indexFrontTwoCell d w) :
    IndexDoubleCharged (indexCells n) i p e d (w,s) := by
  let k := indexTrim (12*w-20*d)
  let m := indexFrontDoubleSplit d w
  let H := height (indexCells n i).1 (indexCells n i).2
  have hroom := indexFrontDouble_room n d w hLo
  have hw : (d:ℤ)<w := by omega
  obtain ⟨hk,hm,hFirst,hLast⟩ := indexFrontDouble_tails h hd w s hroom
  have hm' : m ≤ H := by simpa [H,hi] using hm
  have hsignI : (indexCells n i).1.positive = true := by rw [hi]; rfl
  have hTwice : IndexTwice (indexCells n) i p e d (w,s) := by
    refine indexTwice_short (indexCells_inj n) (indexCells_allowed n) i (w,s)
      k (m-k) (H-m) (by omega) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hJ,hH⟩ := Finset.mem_filter.mp hj
      have hjs := (Finset.mem_filter.mp hJ).2.1
      have hsign := (Finset.mem_filter.mp hJ).2.2.trans hsignI
      have hv := indexSpan_earlier n hJ
      rw [hi,indexFrontTwo_span d w hw] at hv
      have hC := indexGateCenter_eq_span (indexCells n j) w
      simp only [hsign,ite_true] at hC
      have hT : 12*w-20*d < 48*((k:ℤ)+6) := (indexTrim_bounds _ (by omega)).2
      have hS := (indexSpan_height (indexCells n j)).1
      have hMem : indexCells n j ∈ cells n := (indexOrder n j).property
      rcases indexFrontTwo_band h hd w s 20 (by decide) hLo
          (indexCells n j).1 (indexCells n j).2 hMem hsign (by omega) (by omega) with hU|he
      · exact hU
      · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim
    · rw [hsignI]
      exact hFirst
    · rw [hsignI,Nat.add_sub_of_le hk]
      simpa [H,hi] using hLast
  apply IndexDoubleCharged.of_square
  intro A Y hA hY
  obtain ⟨Q,hQ,hYY⟩ := hTwice A Y hA hY
  exact indexLift_cancel_eval h _ hQ hYY

end Gates
end FibFrame
