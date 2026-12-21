module

public import IndexLateEightFarBand

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d : ℕ}

theorem indexLateEight_far_tails (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hHi : 12*w+24 ≤ 3*(d:ℤ)) :
    let k := indexOriginSplit d w
    let B := IndexFamily.firstEven.negCell d w
    let l := height B.1 B.2
    let m := indexTailSixSplit d w
    let H := height (indexPlusNegCell d w).1 (indexPlusNegCell d w).2
    k ≤ l ∧ l ≤ m ∧ m ≤ H ∧
      (indexTail false k (l-k)).map (indexEval p e d (w,s))=indexZeroBlock ∧
      (indexTail false l (m-l)).map (indexEval p e d (w,s))=indexZeroBlock ∧
      (indexTail false m (H-m)).map (indexEval p e d (w,s))=indexZeroBlock := by
  dsimp only
  let k := indexOriginSplit d w
  let B := IndexFamily.firstEven.negCell d w
  let l := height B.1 B.2
  let m := indexTailSixSplit d w
  let H := height (indexPlusNegCell d w).1 (indexPlusNegCell d w).2
  have hlt : 12*w < IndexFamily.firstEven.right*d := by
    change 12*w<6*(d:ℤ)
    omega
  have hspan := indexSpan_height B
  rw [show B=IndexFamily.firstEven.negCell d w from rfl,indexSpan_negCell .firstEven d w hlt hw] at hspan
  change 48*((l:ℤ)-2) ≤ 6*d-12*w ∧ 6*d-12*w < 48*((l:ℤ)-1) at hspan
  obtain ⟨hm,hmb,_,_⟩ := indexLateEight_split_bounds d w hd (by omega)
  obtain ⟨hk,hI⟩ := indexNeg_short_tail h (by omega) .firstEven w s hw
    (by change 12*w+24 ≤ 4*(d:ℤ); omega) hlt
  change k≤l at hk
  change (indexTail false k (l-k)).map (indexEval p e d (w,s))=indexZeroBlock at hI
  have hlm : l ≤ m := by omega
  refine ⟨hk,hlm,hm,hI,?_,(indexLateEight_last h hd w s (by omega)).2⟩
  change (indexTail false l (m-l)).map (indexEval p e d (w,s))=indexZeroBlock
  have hm' : 9*(d:ℤ)+24≤12*(w+4*(m:ℤ)) := hmb
  rw [indexTail_at_reverse h]
  rw [indexTail_first_pair_zero h hd (w+4*(l:ℤ)) s (m-l) (by omega) (by omega)]
  simp [Block.adj,indexZeroBlock]

end FibFrame.Gates
