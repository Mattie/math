module

public import IndexChargeSpan

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass
namespace FibFrame.Gates

def indexRawCenter (k : ℕ) (w : ℤ) (b : ℕ) : ℤ :=
  12*w+((24/k:ℕ):ℤ)*b

def indexRawOffset (k b : ℕ) : Prop :=
  (k=6 ∧ 1≤b ∧ b≤12) ∨ (k=8 ∧ 2≤b ∧ b≤17)

theorem indexRawCenter_rank {k b d : ℕ} (hk : k=2 ∨ k=6 ∨ k=8) {w l : ℤ}
    (h : (k:ℤ)*w+2*b = 2*(d:ℤ)*l) :
    indexRawCenter k w b = ((24/k:ℕ):ℤ)*l*d := by
  rcases hk with rfl|rfl|rfl <;>
    norm_num [indexRawCenter] at h ⊢ <;>
    apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide)
  · linear_combination 12*h
  · linear_combination 4*h
  · linear_combination 3*h

theorem indexRawCenter_bounds {k b : ℕ} (hk : indexRawOffset k b) (w : ℤ) :
    12*w ≤ indexRawCenter k w b ∧ indexRawCenter k w b ≤ 12*w+51 := by
  rcases hk with ⟨rfl,hb⟩|⟨rfl,hb⟩ <;> norm_num [indexRawCenter] <;> omega

theorem indexRawBand_hit (f : IndexFamily) {k b d : ℕ} (hk : k=2 ∨ k=6 ∨ k=8)
    (hd : 400 < d) {w l : ℤ} (h : (k:ℤ)*w+2*b = 2*(d:ℤ)*l)
    (hl : f.left*d-400 ≤ indexRawCenter k w b) (hu : indexRawCenter k w b ≤ f.right*d+400) :
    f.atLayer k l := by
  rw [indexRawCenter_rank hk h] at hl hu
  exact f.band_slot (Or.inr hk) d l hd hl hu

theorem indexRawBand_Lucas (f : IndexFamily) (d : ℕ) (hd : 400 < d) (w : ℤ)
    (hl : f.left*d-400 ≤ 12*w+24) (hu : 12*w+24 ≤ f.right*d+400) :
    ¬ (2*(d:ℤ)) ∣ w+d+2 := by
  rintro ⟨l,h⟩
  have hh := indexRawBand_hit f (k:=2) (b:=2) (Or.inl rfl) hd (w:=w) (l:=2*l-1)
    (by linear_combination 2*h) hl hu
  cases f <;> norm_num [IndexFamily.atLayer] at hh
  omega

theorem indexRawBand_left (f : IndexFamily) {k b d : ℕ} (hk : indexRawOffset k b)
    (hd : 400 < d) {w : ℤ} (h : (2*(d:ℤ)) ∣ (k:ℤ)*w+2*b)
    (hl : f.left*d-400 ≤ indexRawCenter k w b) (hu : indexRawCenter k w b < f.right*d) :
    k=f.posMode.slope ∧ indexRawCenter k w b = f.left*d := by
  obtain ⟨l,hlr⟩ := h
  have hK : k=2 ∨ k=6 ∨ k=8 := by
    rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hL := indexRawBand_hit f hK hd hlr hl (by omega)
  rw [indexRawCenter_rank hK hlr] at hu ⊢
  cases f
  case fifth =>
    rcases hL with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [IndexFamily.posMode,IndexFamily.right,IndexFamily.left,Mode.slope] at hu; norm_num [IndexFamily.posMode,IndexFamily.left,Mode.slope]
  all_goals
    rcases hL with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [IndexFamily.posMode,IndexFamily.right,IndexFamily.left,Mode.slope] at hu; norm_num [IndexFamily.posMode,IndexFamily.left,Mode.slope]
theorem indexRawBand_fifth_right {k b d : ℕ} (hk : indexRawOffset k b)
    (hd : 400 < d) {w : ℤ} (h : (2*(d:ℤ)) ∣ (k:ℤ)*w+2*b)
    (hl : 21*(d:ℤ) < indexRawCenter k w b) (hu : indexRawCenter k w b ≤ 24*(d:ℤ)+400) :
    indexRawCenter k w b = 24*(d:ℤ) := by
  obtain ⟨l,hlr⟩ := h
  have hK : k=2 ∨ k=6 ∨ k=8 := by
    rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hL := indexRawBand_hit .fifth hK hd hlr (by simpa [IndexFamily.left] using
    (show 21*(d:ℤ)-400 ≤ indexRawCenter k w b by omega)) hu
  rw [indexRawCenter_rank hK hlr] at hl ⊢
  rcases hk with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
    norm_num [IndexFamily.atLayer] at hL hl ⊢
  · omega
  · rcases hL with rfl|rfl <;> omega

theorem indexRawCenter_unique {k b c : ℕ} (hb : indexRawOffset k b) (hc : indexRawOffset k c)
    (w : ℤ) (j v : ℕ)
    (hh : indexRawCenter k (w+4*(j:ℤ)) b = indexRawCenter k (w+4*(v:ℤ)) c) : j=v := by
  rcases hb with ⟨rfl,hb⟩|⟨rfl,hb⟩ <;>
    norm_num [indexRawOffset,indexRawCenter] at hc hh <;> omega

theorem indexRawPath_left (f : IndexFamily) (d H v : ℕ) (hd : 400 < d)
    (w : ℤ) (b : ℕ)
    (hLo : f.left*d-400 ≤ 12*w) (hHi : 12*(w+4*(H:ℤ))+24 ≤ f.right*d)
    (hb : indexRawOffset f.posMode.slope b)
    (hRef : indexRawCenter f.posMode.slope (w+4*(v:ℤ)) b = f.left*d) :
    ∀ j < H, j ≠ v → indexRawRankFree d (w+4*(j:ℤ)) := by
  intro j hj hne
  have hc (k c : ℕ) (hc : indexRawOffset k c)
      (hz : (2*(d:ℤ)) ∣ (k:ℤ)*(w+4*(j:ℤ))+2*c) : False := by
    have hh := indexRawCenter_bounds hc (w+4*(j:ℤ))
    obtain ⟨hK,hV⟩ := indexRawBand_left f hc hd hz (by omega) (by omega)
    subst k
    exact hne (indexRawCenter_unique hc hb w j v (hV.trans hRef.symm))
  refine ⟨indexRawBand_Lucas f d hd _ (by omega) (by omega),?_,?_⟩
  · intro c hc₀ hz
    exact hc 6 (1+c) (Or.inl ⟨rfl,by omega,by omega⟩) (by push_cast; exact hz)
  · intro c hc₀ hz
    exact hc 8 (2+c) (Or.inr ⟨rfl,by omega,by omega⟩) (by push_cast; exact hz)

theorem indexRawPath_fifth (d H v : ℕ) (hd : 400 < d) (w : ℤ)
    (hLo : 21*(d:ℤ) < 12*w) (hHi : 12*(w+4*(H:ℤ))+3 ≤ 24*(d:ℤ)+400)
    (hRef₆ : ∃ b, indexRawOffset 6 b ∧ indexRawCenter 6 (w+4*(v:ℤ)) b = 24*(d:ℤ))
    (hRef₈ : ∃ b, indexRawOffset 8 b ∧ indexRawCenter 8 (w+4*(v:ℤ)) b = 24*(d:ℤ)) :
    ∀ j < H, j ≠ v → indexRawRankFree d (w+4*(j:ℤ)) := by
  intro j hj hne
  have hc (k c : ℕ) (hc : indexRawOffset k c)
      (hr : ∃ b, indexRawOffset k b ∧ indexRawCenter k (w+4*(v:ℤ)) b = 24*(d:ℤ))
      (hz : (2*(d:ℤ)) ∣ (k:ℤ)*(w+4*(j:ℤ))+2*c) : False := by
    have hh := indexRawCenter_bounds hc (w+4*(j:ℤ))
    have hV := indexRawBand_fifth_right hc hd hz (by omega) (by omega)
    obtain ⟨b,hb,hV'⟩ := hr
    exact hne (indexRawCenter_unique hc hb w j v (hV.trans hV'.symm))
  refine ⟨indexRawBand_Lucas .fifth d hd _ (by dsimp [IndexFamily.left]; omega)
    (by dsimp [IndexFamily.right]; omega),?_,?_⟩
  · intro c hc₀ hz
    exact hc 6 (1+c) (Or.inl ⟨rfl,by omega,by omega⟩) hRef₆ (by push_cast; exact hz)
  · intro c hc₀ hz
    exact hc 8 (2+c) (Or.inr ⟨rfl,by omega,by omega⟩) hRef₈ (by push_cast; exact hz)

end FibFrame.Gates
