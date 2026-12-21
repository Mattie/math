module

public import IndexOrigin
public import IndexStartSlice

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass FibonacciSpacing
namespace FibFrame.Gates
open Packed
variable {p e d : ℕ}

/-- The double step at label zero is the sole singular step in this range. -/
theorem indexOrigin_free (hd : 400 < d) (w : ℤ) (H v : ℕ)
    (hlo : -400 ≤ 12*w) (hhi : 12*(w+4*(H:ℤ))+24 ≤ 3*d)
    (h₀ : w+4*(v:ℤ) = -2 ∨ w+4*(v:ℤ) = -4) :
    ∀ j < H, j ≠ v → indexRawRankFree d (w+4*(j:ℤ)) := by
  intro j hj hn
  have hfree {z : ℤ} (hl : -2*(d:ℤ) < z) (hr : z < 2*(d:ℤ))
      (h0 : z ≠ 0) : ¬(2*(d:ℤ)) ∣ z := by
    rcases lt_or_gt_of_ne h0 with h|h
    · exact indexNoRankBetween d (-1) z (by omega) (by omega) (by omega)
    · exact indexNoRankBetween d 0 z (by omega) (by omega) (by omega)
  refine ⟨hfree (by omega) (by omega) (by omega),?_,?_⟩
  · intro k hk
    apply hfree <;> omega
  · intro k hk
    apply hfree <;> omega

theorem indexOrigin_zero (h : IndexRootParameters p e d) (hd : 400 < d) (w : ℤ)
    (s : Bool) (H : ℕ) (hw : w%2=0) (hlo : w ≤ -2) (hhi : (d:ℤ)-1 ≤ 4*(w+4*(H:ℤ))) :
    indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) H = indexZeroBlock := by
  rw [← indexOrigin_shift h]
  exact indexStart_rootProduct_zero_of_cover h (by omega) _ (!s) H (by omega) (by omega) (by omega)

theorem indexOrigin_positive_pivot (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=0)
    (hl : 2 ≤ w) (hr : 12*w+24 ≤ 3*(d:ℤ))
    (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S) :
    ∃ i j : Fin 2, IsUnit (((U true (height .onePos (w/2).toNat)).map
      (g.comp (indexEval p e d (w,s)))).mat i j) := by
  let H := height .onePos (w/2).toNat
  let v := 1
  have hH : H = (w/2).toNat/2+2 := rfl
  have hv : v < H := by dsimp [v]; omega
  rw [← Block.map_map,indexForward_at h]
  apply indexBlock_unit_of_top _ (indexRootProduct_top h P hp (w-4*(H:ℤ)) s H v hv ?_) g
  apply indexOrigin_free hd
  · omega
  · omega
  · change w-4*(H:ℤ)+4*1 = -2 ∨ w-4*(H:ℤ)+4*1 = -4
    omega

theorem indexOrigin_adj_unit {S : Type*} [CommRing S] (M : Block S) {i j : Fin 2}
    (h : IsUnit (M.mat i j)) : ∃ i j : Fin 2, IsUnit (M.adj.mat i j) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1,1,h⟩
  · exact ⟨0,1,h.neg⟩
  · exact ⟨1,0,h.neg⟩
  · exact ⟨0,0,h⟩

theorem indexOrigin_negative_pivot (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=0)
    (hl : w ≤ -2) :
    let r := (-w/2).toNat
    let k := indexTrim (-12*w)
    let H := height .oneNeg r
    k < H ∧ (poly .oneNeg r)^2 ∣ (indexTail false k (H-k)).det ∧
      ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
        ∃ i j : Fin 2, IsUnit (((indexTail false k (H-k)).map
          (g.comp (indexEval p e d (w,s)))).mat i j) := by
  dsimp only
  let r := (-w/2).toNat
  let H := height .oneNeg r
  let k := indexTrim (-12*w)
  let j := slot .oneNeg r
  have hR : 0 < r ∧ 2*(r:ℤ) = -w := by dsimp [r]; omega
  have hr : allowed .oneNeg r := ⟨hR.1,trivial⟩
  have hH : H = r/2+2 := rfl
  have hk : k = r/2-5 := by unfold k indexTrim; omega
  have hj : j < H ∧ index .oneNeg r + 2*j = r := turn_neg hr rfl
  have h₁ : 1 ≤ index .oneNeg r := (index_bounds hr).1
  have h₂ : index .oneNeg r < 3 := (index_bounds hr).2.1
  have hkj : k ≤ j := by omega
  refine ⟨hkj.trans_lt hj.1,(index_reverse_square_hop hr).trans
    (indexTail_hop_det_dvd false k (H-k) j hkj (by omega)),?_⟩
  intro S _ _ g
  rw [← Block.map_map,indexTail_at_reverse h,Block.map_adj]
  obtain ⟨a,b,hu⟩ := indexBlock_unit_of_top _
    (indexRootProduct_top (d:=d) ‹IndexRootParameters p e d› P hp (w+4*(k:ℤ)) s
      (H-k) (j-k) (by omega) (indexOrigin_free hd _ _ _ (by omega) (by omega) (by omega))) g
  exact indexOrigin_adj_unit _ hu

end FibFrame.Gates
