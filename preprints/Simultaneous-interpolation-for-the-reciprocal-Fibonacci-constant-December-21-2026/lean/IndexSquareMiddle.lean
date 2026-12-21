module

public import IndexSquareStep

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates
open Packed

variable {N : ℕ}

private theorem indexSquare_map_zero {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : R × R) (M : Block R)
    (h : f (indexRow A M).1 = 0 ∧ f (indexRow A M).2 = 0) :
    indexRow (Prod.map f f A) (M.map f) = (0,0) :=
  (indexRow_map f A M).symm.trans (Prod.ext h.1 h.2)

theorem indexTwice_middle {p e d : ℕ} {b : Fin N → Cell}
    (hr : ∀ i, allowed (b i).1 (b i).2) (i j : Fin N) (hji : j < i)
    (a : IndexLabel)
    (u v : ℕ) (huv : u+v = height (b i).1 (b i).2)
    (hTail : (indexTail (b i).1.positive u v).map (indexEval p e d a) = indexZeroBlock)
    (hEarlier : indexEval p e d a (indexGate (b j)) = 0)
    (hUnit : ∀ k ∈ indexEarlier b i, IsUnit (indexEval p e d a (indexGate (b k))))
    (M : Block (IndexRootRing p e d))
    (hM : (U (b i).1.positive u).map (indexEval p e d a) = M.adj)
    (hCross : M.mul ((integralPath (b j).1 (b j).2).map (indexEval p e d a)) = indexZeroBlock)
    (hPivot : ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
      ∃ k l : Fin 2, IsUnit (((integralPath (b j).1 (b j).2).map
        (g.comp (indexEval p e d a))).mat k l)) :
    IndexTwice b i p e d a := by
  let f := indexEval p e d a
  have hUnit' : IsUnit (f (indexPrior b i)) := by
    unfold indexPrior
    rw [map_prod]
    exact IsUnit.prod_iff.mpr hUnit
  refine indexTwice_of_split i a u v huv 1 _ one_ne_zero hUnit' (one_mul _) ?_ hTail
  intro A hA
  refine ⟨indexRow A (U (b i).1.positive u), by simp, ?_⟩
  obtain ⟨h₁,h₂⟩ := indexRow_vanish_of_output (hr j) (AdjoinRoot.mk_eq_zero.mp (hA j hji))
  have hEarlier' : indexRow (Prod.map f f A) ((integralPath (b j).1 (b j).2).map f) = (0,0) :=
    indexSquare_map_zero f _ _ ⟨by simpa [show f (poly (b j).1 (b j).2) = 0 from hEarlier] using map_dvd f h₁,
      by simpa [show f (poly (b j).1 (b j).2) = 0 from hEarlier] using map_dvd f h₂⟩
  suffices hz : ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
      indexRow (Prod.map (g.comp f) (g.comp f) A) ((U (b i).1.positive u).map (g.comp f)) = (0,0) by
    have hx (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S) :=
      (indexRow_map (g.comp f) A (U (b i).1.positive u)).trans (hz S g)
    exact Prod.ext (indexEqZero_of_locals _ (fun S _ _ g => congrArg Prod.fst (hx S g)))
      (indexEqZero_of_locals _ (fun S _ _ g => congrArg Prod.snd (hx S g)))
  intro S _ _ g
  let F := g.comp f
  have he : (U (b i).1.positive u).map F = (M.map g).adj := by
    rw [← Block.map_map,hM,Block.map_adj]
  have hc : (M.map g).mul ((integralPath (b j).1 (b j).2).map F) = indexZeroBlock := by
    rw [← Block.map_map,← Block.map_mul,hCross]
    simp [indexZeroBlock,Block.map]
  have ha : indexRow (Prod.map F F A) ((integralPath (b j).1 (b j).2).map F) = (0,0) := by
    rw [← Block.map_map]
    change indexRow (Prod.map g g (Prod.map f f A)) (((integralPath (b j).1 (b j).2).map f).map g) = _
    rw [← indexRow_map]
    rw [hEarlier']
    simp
  obtain ⟨k,l,hu⟩ := hPivot S g
  rw [he]
  exact indexMiddle_charge _ _ _ k l hu hc ha

end FibFrame.Gates
