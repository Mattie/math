module

public import IndexEndPair
public import IndexEndBand
public import IndexMoreGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

def indexEndTrim (d : ℕ) (w : ℤ) : ℕ := indexTrim (15*(d:ℤ)-12*w)

theorem indexEnd_split_bounds (C w : ℤ) (h : 12*w ≤ C) :
    C ≤ 12*(w+4*(indexMoreSplit C w:ℤ)) ∧ 12*(w+4*(indexMoreSplit C w:ℤ)) ≤ C+47 := by
  have H : 0 ≤ (C-12*w+47)/48 := by omega
  have hh := Int.toNat_of_nonneg H
  unfold indexMoreSplit
  omega

theorem indexEnd_three_tails {p e d : ℕ} (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hLo : 12*w+24 ≤ 15*(d:ℤ)) :
    let B := IndexFamily.fifth.negCell d w
    let H := height B.1 B.2
    let k := indexEndTrim d w
    ∃ a b c : ℕ, k+a+b+c = H ∧
      (indexTail false k a).map (indexEval p e d (w,s)) = indexZeroBlock ∧
      (indexTail false (k+a) b).map (indexEval p e d (w,s)) = indexZeroBlock ∧
      (indexTail false (k+a+b) c).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let f := IndexFamily.fifth
  let B := f.negCell d w
  let H := height B.1 B.2
  let k := indexEndTrim d w
  let m₁ := indexMoreSplit (17*(d:ℤ)) w
  let m₂ := indexMoreSplit (20*(d:ℤ)+100) w
  have hK := indexTrim_bounds (15*(d:ℤ)-12*w) (by omega)
  change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hK
  have h₁ := indexEnd_split_bounds (17*(d:ℤ)) w (by omega)
  have h₂ := indexEnd_split_bounds (20*(d:ℤ)+100) w (by omega)
  change _ ≤ 12*(w+4*(m₁:ℤ)) ∧ 12*(w+4*(m₁:ℤ)) ≤ _ at h₁
  change _ ≤ 12*(w+4*(m₂:ℤ)) ∧ 12*(w+4*(m₂:ℤ)) ≤ _ at h₂
  have hSpan := indexSpan_height B
  have hw' : f.parity w := hw
  rw [show B = f.negCell d w from rfl,indexSpan_negCell f d w (by dsimp [f,IndexFamily.right]; omega) hw'] at hSpan
  change 48*((H:ℤ)-2) ≤ 24*(d:ℤ)-12*w ∧ 24*(d:ℤ)-12*w < 48*((H:ℤ)-1) at hSpan
  have hk1 : k ≤ m₁ := by omega
  have h12 : m₁ ≤ m₂ := by omega
  have h2H : m₂ ≤ H := by omega
  let a := m₁-k
  let b := m₂-m₁
  let c := H-m₂
  have ha : k+a=m₁ := Nat.add_sub_of_le hk1
  have hb : m₁+b=m₂ := Nat.add_sub_of_le h12
  refine ⟨a,b,c,by rw [ha,hb,Nat.add_sub_of_le h2H],?_,?_,?_⟩
  · rw [indexTail_at_reverse h]
    have hz := indexEnd_pair_cover false h hd (w+4*(k:ℤ)) s a
      (by simp; omega) (by simp; dsimp [a]; omega)
    rw [hz]
    simp [Block.adj,indexZeroBlock]
  · rw [ha,indexTail_at_reverse h]
    have hz := indexEnd_pair_cover true h hd (w+4*(m₁:ℤ)) s b
      (by simp; omega) (by simp; dsimp [b]; omega)
    rw [hz]
    simp [Block.adj,indexZeroBlock]
  · rw [ha,hb]
    let W := w+4*(m₂:ℤ)
    have hP : f.parity W := (f.parity_shift w (m₂:ℤ)).mpr hw'
    obtain ⟨j,r,hjr,hPair⟩ := f.contains_pair d c W (by omega)
      (by dsimp [W,f,IndexFamily.left]; omega) (by dsimp [W,c,f,IndexFamily.right]; omega) hP
    exact indexTail_root_zero h (by omega) (w,s) false m₂ c j r hjr hPair

end FibFrame.Gates
