module

public import IndexHalfGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d : ℕ}

private theorem indexHalf_raw_slot (rev : Bool) (d : ℕ) (w : ℤ)
    (hLo : indexHalfLeft rev*d < 12*w) :
    let A := indexHalfPosCell rev d w
    let H := height A.1 A.2
    ∃ v < H, ∃ b, indexRawOffset 6 b ∧
      indexRawCenter 6 (w-4*(H:ℤ)+4*(v:ℤ)) b = indexHalfLeft rev*d := by
  dsimp only
  let A := indexHalfPosCell rev d w
  let H := height A.1 A.2
  let J := turn A.1 A.2
  let b := index A.1 A.2
  have hMode : A.1 = .sixPos := rfl
  have hSpan := indexHalf_pos_span rev d w hLo
  have hSpan' : 4*(A.2:ℤ) = 12*w-indexHalfLeft rev*d := by
    change indexSpan A = _ at hSpan
    simpa only [indexSpan,hMode,Mode.slope,Nat.reduceDiv,Nat.cast_ofNat] using hSpan
  have hr : allowed A.1 A.2 := by
    rw [hMode]
    exact ⟨by omega,trivial⟩
  obtain ⟨hJ,hH,he⟩ := turn_pos hr (by rw [hMode]; rfl)
  have hd := index_bounds hr
  have hb : indexRawOffset 6 b := by
    change 1 ≤ b ∧ b < start A.1+2*A.1.slope ∧ _ at hd
    norm_num [hMode,start,Mode.slope,indexRawOffset] at hd ⊢
    omega
  have hv : H-J < H := Nat.sub_lt (hJ.trans_le hH) hJ
  refine ⟨H-J,hv,b,hb,?_⟩
  have hslot : (A.2:ℤ)+(b:ℤ) = 12*J := by
    change A.2+b = 2*A.1.slope*J at he
    rw [hMode] at he
    exact_mod_cast he
  change indexRawCenter 6 (w-4*(H:ℤ)+4*((H-J:ℕ):ℤ)) b = indexHalfLeft rev*d
  rw [indexRawCenter,Nat.cast_sub hH]
  change 12*(w-4*(H:ℤ)+4*((H:ℤ)-J))+4*b=indexHalfLeft rev*d
  linear_combination 4*hslot-hSpan'

private theorem indexHalf_raw_free (rev : Bool) (hd : 400 < d)
    (w : ℤ) (H v b : ℕ) (hb : indexRawOffset 6 b)
    (hLo : indexHalfLeft rev*d-400 ≤ 12*w)
    (hHi : 12*(w+4*(H:ℤ))+24 ≤ indexHalfRight rev*d)
    (hRef : indexRawCenter 6 (w+4*(v:ℤ)) b = indexHalfLeft rev*d) :
    ∀ j < H, j ≠ v → indexRawRankFree d (w+4*(j:ℤ)) := by
  intro j hj hne
  let W := w+4*(j:ℤ)
  have hLucas : ¬ (2*(d:ℤ)) ∣ W+d+2 := by
    rintro ⟨l,hl⟩
    have hh : 12*W+24 = (24*l-12)*d := by linear_combination 12*hl
    have h₁ : indexHalfLeft rev*d-400 ≤ (24*l-12)*d := by dsimp [W] at hh ⊢; omega
    have h₂ : (24*l-12)*d ≤ indexHalfRight rev*d+400 := by dsimp [W] at hh ⊢; omega
    have hL := index_band_integer (by omega : 400 < (d:ℤ)) h₁ h₂
    cases rev <;> simp [indexHalfLeft,indexHalfRight] at hL <;> omega
  have hS₆ (c : ℕ) (hc : indexRawOffset 6 c) (hz : (2*(d:ℤ)) ∣ 6*W+2*c) : False := by
    obtain ⟨l,hl⟩ := hz
    have hr := indexRawCenter_rank (k:=6) (b:=c) (d:=d) (w:=W) (l:=l) (Or.inr (Or.inl rfl)) (by exact hl)
    have hh := indexRawCenter_bounds hc W
    have h₁ : indexHalfLeft rev*d-400 ≤ (4*l)*d := by
      norm_num at hr
      dsimp [W] at hr hh
      omega
    have h₂ : (4*l)*d ≤ indexHalfRight rev*d+400 := by
      norm_num at hr
      dsimp [W] at hr hh
      omega
    have hL := index_band_integer (by omega : 400 < (d:ℤ)) h₁ h₂
    have he : indexRawCenter 6 W c = indexHalfLeft rev*d := by
      cases rev
      · have he : l=2 := by simp [indexHalfLeft,indexHalfRight] at hL; omega
        subst l
        exact hr
      · have he : l = -1 := by simp [indexHalfLeft,indexHalfRight] at hL; omega
        subst l
        exact hr
    exact hne (indexRawCenter_unique hc hb w j v (he.trans hRef.symm))
  have hS₈ (c : ℕ) (hc : indexRawOffset 8 c) (hz : (2*(d:ℤ)) ∣ 8*W+2*c) : False := by
    obtain ⟨l,hl⟩ := hz
    have hr := indexRawCenter_rank (k:=8) (b:=c) (d:=d) (w:=W) (l:=l) (Or.inr (Or.inr rfl)) (by exact hl)
    have hh := indexRawCenter_bounds hc W
    have h₁ : indexHalfLeft rev*d-400 ≤ (3*l)*d := by
      norm_num at hr
      dsimp [W] at hr hh
      omega
    have hstrict : indexRawCenter 8 W c < indexHalfRight rev*d := by dsimp [W] at hh ⊢; omega
    have h₂ : (3*l)*d ≤ indexHalfRight rev*d+400 := by norm_num at hr; omega
    have hL := index_band_integer (by omega : 400 < (d:ℤ)) h₁ h₂
    cases rev
    · have he : l=3 := by simp [indexHalfLeft,indexHalfRight] at hL; omega
      subst l
      norm_num [indexHalfRight] at hr hstrict
      omega
    · have he : l = -1 := by simp [indexHalfLeft,indexHalfRight] at hL; omega
      subst l
      norm_num [indexHalfRight] at hr hstrict
      omega
  refine ⟨hLucas,?_,?_⟩
  · intro c hc hz
    exact hS₆ (1+c) (Or.inl ⟨rfl,by omega,by omega⟩) (by push_cast; exact hz)
  · intro c hc hz
    exact hS₈ (2+c) (Or.inr ⟨rfl,by omega,by omega⟩) (by push_cast; exact hz)

theorem indexHalf_middle_pivot (rev : Bool) (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool)
    (hLo : indexHalfLeft rev*d+24 ≤ 12*w) (hHi : 12*w+24 ≤ indexHalfRight rev*d)
    (R : Type) [CommRing R] [IsLocalRing R] (g : IndexRootRing p e d →+* R) :
    let A := indexHalfPosCell rev d w
    ∃ i j : Fin 2, IsUnit (((integralPath A.1 A.2).map (g.comp (indexEval p e d (w,s)))).mat i j) := by
  dsimp only
  let A := indexHalfPosCell rev d w
  let H := height A.1 A.2
  have hA := indexSpan_height A
  rw [show A = indexHalfPosCell rev d w from rfl,indexHalf_pos_span rev d w (by omega)] at hA
  change 48*((H:ℤ)-2) ≤ 12*w-indexHalfLeft rev*d ∧ 12*w-indexHalfLeft rev*d < 48*((H:ℤ)-1) at hA
  obtain ⟨v,hv,b,hb,hRef⟩ := indexHalf_raw_slot rev d w (by omega)
  have hsign : A.1.positive = true := rfl
  rw [← Block.map_map,integralPath,hsign,indexForward_at h]
  exact indexBlock_unit_of_top _ (indexRootProduct_top h P hp (w-4*(H:ℤ)) s H v hv
    (indexHalf_raw_free rev hd _ H v b hb (by omega) (by omega) hRef)) g

end FibFrame.Gates
