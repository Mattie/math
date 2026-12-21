module

public import IndexExceptionCertificate
public import IndexMiddle

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

theorem indexException_rem {d : ℕ} {w : ℤ} (hw : w%2=0) (hr : 24*(d:ℤ)+24 ≤ 12*w) :
    0 < (indexExceptionCell d w).2 ∧
      2*((indexExceptionCell d w).2:ℤ) = w-2*d := by
  change 0 < ((w-2*(d:ℤ))/2).toNat ∧ 2*((((w-2*(d:ℤ))/2).toNat:ℕ):ℤ) = w-2*d
  omega

theorem indexException_root {p e d : ℕ} (h : IndexRootParameters p e d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hr : 24*(d:ℤ)+24 ≤ 12*w) :
    indexEval p e d (w,s) (indexGate (indexExceptionCell d w)) = 0 :=
  indexCharge_one h w s _ (indexException_rem hw hr).1 true (indexException_rem hw hr).2

theorem indexException_geometry {p e d : ℕ} (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=0)
    (hr : 24*(d:ℤ)+24 ≤ 12*w) :
    let B := indexExceptionCell d w
    let H := height B.1 B.2
    let k := indexTrim (12*w-24*(d:ℤ))
    let Ho := height (IndexFamily.fifth.posCell d w).1 (IndexFamily.fifth.posCell d w).2
    k ≤ H ∧ H ≤ Ho ∧
      (indexGate B)^2 ∣ (indexTail true k (H-k)).det ∧
      ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
        ∃ i j : Fin 2, IsUnit (((indexTail true k (H-k)).map
          (g.comp (indexEval p e d (w,s)))).mat i j) := by
  dsimp only
  let B := indexExceptionCell d w
  let r := B.2
  let H := height .onePos r
  let k := indexTrim (12*w-24*(d:ℤ))
  let Ho := height (IndexFamily.fifth.posCell d w).1 (IndexFamily.fifth.posCell d w).2
  let b := index .onePos r
  let J := turn .onePos r
  let v := H-J
  have hR := indexException_rem hw hr
  change 0 < r ∧ 2*(r:ℤ)=w-2*d at hR
  have hAllowed : allowed .onePos r := ⟨hR.1,trivial⟩
  have hSlot : slot .onePos r = r/2 := by
    unfold slot turn index start
    change (r+(1+(2-((r+1)%2))%2))/2-1 = r/2
    omega
  have hK : k = r/2-5 := by
    unfold k indexTrim
    omega
  have hh : k ≤ H := by
    change k ≤ r/2+2
    rw [hK]
    omega
  have hr' : IndexFamily.fifth.left*d < 12*w := by simp [IndexFamily.left]; omega
  have hPos := indexSpan_height (IndexFamily.fifth.posCell d w)
  rw [indexSpan_posCell .fifth d w hr'] at hPos
  change 48*((Ho:ℤ)-2) ≤ 12*w-21*d ∧ 12*w-21*d < 48*((Ho:ℤ)-1) at hPos
  have hH : (H:ℤ) = ((r/2:ℕ):ℤ)+2 := by simp [H,height,Mode.slope]
  have hf : H ≤ Ho := by omega
  refine ⟨hh,hf,?_ ,?_⟩
  · apply index_one_square_tail hAllowed
    · change k ≤ slot .onePos r
      rw [hSlot,hK]
      omega
    · change slot .onePos r < k+(H-k)
      rw [hSlot,Nat.add_sub_of_le hh]
      omega
  · intro S _ _ g
    obtain ⟨hJ,hJH,hn⟩ := turn_pos hAllowed (by rfl)
    change 0 < J at hJ
    change J ≤ H at hJH
    have he : (r:ℤ)+(b:ℤ) = 2*J := by exact_mod_cast hn
    have hb₁ : 1 ≤ b := (index_bounds hAllowed).1
    have hb₂ : b < 3 := (index_bounds hAllowed).2.1
    have hv : v < H-k := by dsimp [v,J] at *; omega
    let w₀ := w-4*(H:ℤ)
    have h₆ : ∃ c, indexRawOffset 6 c ∧ indexRawCenter 6 (w₀+4*(v:ℤ)) c = 24*(d:ℤ) := by
      refine ⟨6*b,Or.inl ⟨rfl,by omega,by omega⟩,?_⟩
      simp only [indexRawCenter,w₀,v,Nat.reduceDiv,Nat.cast_mul,Nat.cast_ofNat]
      omega
    have h₈ : ∃ c, indexRawOffset 8 c ∧ indexRawCenter 8 (w₀+4*(v:ℤ)) c = 24*(d:ℤ) := by
      refine ⟨8*b,Or.inr ⟨rfl,by omega,by omega⟩,?_⟩
      simp only [indexRawCenter,w₀,v,Nat.reduceDiv,Nat.cast_mul,Nat.cast_ofNat]
      omega
    have hPos₀ : 21*(d:ℤ)<12*w₀ := by dsimp [w₀]; omega
    have hPos₁ : 12*(w₀+4*((H-k:ℕ):ℤ))+3 ≤ 24*(d:ℤ)+400 := by
      have ht := (indexTrim_bounds (12*w-24*(d:ℤ)) (by omega)).2
      change _ < 48*((k:ℤ)+6) at ht
      dsimp [w₀]
      omega
    change ∃ i j : Fin 2, IsUnit (((indexTail true k (H-k)).map (g.comp (indexEval p e d (w,s)))).mat i j)
    rw [← Block.map_map,indexTail_at_forward h,Nat.add_sub_of_le hh]
    exact indexBlock_unit_of_top _ (indexRootProduct_top h P hp w₀ s (H-k) v hv
      (indexRawPath_fifth d (H-k) v hd w₀ hPos₀ hPos₁ h₆ h₈)) g

end FibFrame.Gates
