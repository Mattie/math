module

public import ThreeAt55

@[expose] public section

/-! Three positions with a small positive midpoint defect force opposing
balanced signs in one square column. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Paired Paired.Balanced Finset

namespace Sparse

variable {p i q g J a h : ℕ} {S : Finset ℕ} {x L : ℤ}

lemma defect_split (hp : 5 ≤ p) (_hpi : p < i) (hiq : i+5 ≤ q)
    (hh : p+q=h) (hg : h+g=2*i) (hx : x=1+3^p+3^i+3^q) :
    ∃ L : ℤ, 0 ≤ L ∧ 8*L < (3:ℤ)^h ∧
      x^2 ≡ L+2*3^h+3^(h+g) [ZMOD (3:ℤ)^(h+g+1)] := by
  let l : ℤ := 1+2*(3^p+3^i+3^q)+3^(p+p)+2*3^(p+i)
  have b (j : ℕ) (hj : j+5 ≤ h) : 243*(3:ℤ)^j ≤ 3^h := by
    rw [mul_comm,show (243:ℤ) = 3^5 by decide,←pow_add]
    exact pow_le_pow_right₀ (by decide) hj
  refine ⟨l,by dsimp [l]; positivity,?_,?_⟩
  · have b0 := b 0 (by omega)
    rw [pow_zero] at b0
    dsimp [l]
    linarith only [b0,b p (by omega),b i (by omega),b q (by omega),
      b (p+p) (by omega),b (p+i) (by omega)]
  · have big (j : ℕ) (hj : h+g+1 ≤ j) : (3:ℤ)^j ≡ 0 [ZMOD (3:ℤ)^(h+g+1)] :=
      Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hj)
    have high := ((big (i+q) (by omega)).mul_left 2).add (big (q+q) (by omega))
    have eq : x^2 = l+2*3^h+3^(h+g)+(2*3^(i+q)+3^(q+q)) := by
      rw [hg,←hh,hx]
      simp only [l,pow_add,pow_mul']
      ring
    rw [eq]
    simpa only [mul_zero,add_zero] using high.add_left (l+2*3^h+3^(h+g))

lemma defect_minus (hg : 1 ≤ g) (h0 : 0 ≤ L) (hL : 8*L < (3:ℤ)^h)
    (he : x^2 ≡ L+2*3^h+3^(h+g) [ZMOD (3:ℤ)^(h+g+1)]) :
    sdigit (aa g*x^2) (h+g)= -1 := by
  rw [sdigit_equiv (he.mul_left (aa g)) (by omega : h+g < h+g+1)]
  have eq : aa g*(L+2*3^h+3^(h+g))-3^(h+g)*(aa g+1) = aa g*L-3^h := by
    rw [pow_add]
    linear_combination (3:ℤ)^h*two g
  have tg := two g
  have b : 3*(3:ℤ)^h ≤ 3^(h+g) := by
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by decide) (by omega)
  have l : 0 ≤ aa g * L := mul_nonneg (word3 g).nonneg h0
  have u : 2*(aa g*L) ≤ (3:ℤ)^(h+g) := by
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_left (show L ≤ (3:ℤ)^h by omega) (pos3i g).le,
      congrArg (fun y => y*L) tg,h0]
  refine (rounded_digit (z:=aa g*(L+2*3^h+3^(h+g))) (v:=aa g+1) (k:=h+g)
    (by rw [eq]; omega) (by rw [eq]; omega)).trans ?_
  exact (Carry.long_low_congr ((Carry.long_aa_unit hg).add_right 1)).trans (by decide)

lemma defect_plus (hg : 1 ≤ g) (h0 : 0 ≤ L) (hL : 8*L < (3:ℤ)^h)
    (he : x^2 ≡ L+2*3^h+3^(h+g) [ZMOD (3:ℤ)^(h+g+1)]) :
    ∃ j ≤ 2, sdigit (aa j*x^2) (h+g)=1 := by
  by_cases h₁ : g=1
  · subst g
    refine ⟨2,le_rfl,?_⟩
    rw [show aa 2=4 by rfl,sdigit_equiv (he.mul_left 4) (by omega : h+1 < h+1+1)]
    exact (rounded_digit (z:=4*(L+2*3^h+3^(h+1))) (v:=7) (k:=h+1)
      (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)).trans (by decide)
  have b : 9*(3:ℤ)^h ≤ 3^(h+g) := by
    rw [show (9:ℤ) = 3^2 by decide,←pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  refine ⟨1,by decide,?_⟩
  rw [show aa 1=1 by rfl,one_mul,sdigit_equiv he (by omega : h+g < h+g+1)]
  exact (rounded_digit (z:=L+2*3^h+3^(h+g)) (v:=1) (k:=h+g)
    (by omega) (by omega)).trans (by decide)

theorem Free.defect (hf : Free a J S) (hj : 6 ≤ J) (ha : 6 ≤ a)
    (hp : p ∈ S) (hi : i ∈ S) (hq : q ∈ S)
    (hpi : p < i) (hiq : i < q) : 2*i ≤ p+q ∨ p+q+J < 2*i := by
  by_contra! bad
  let g := 2*i-(p+q)
  have hg : 1 ≤ g := by dsimp [g]; omega
  have hg' : g ≤ J := by dsimp [g]; omega
  have eq : p+q+g=2*i := by dsimp [g]; omega
  have dp := hf.limits hj ha hp
  have di := hf.limits hj ha hi
  have dv := hf.distance hj ha hi hq hiq
  obtain ⟨e,ch,h⟩ := hf.attain (T:={p,i,q}) (by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> assumption)
  have hx : lowBlock a e = 1+3^p+3^i+3^q := by
    rw [h,marks,sum_insert (by simp; omega),sum_insert (by simp; omega),sum_singleton]
    ring
  obtain ⟨L,h0,hL,he⟩ := defect_split (by omega) hpi (by omega) rfl eq hx
  have minus := defect_minus hg h0 hL he
  obtain ⟨j,hj',plus⟩ := defect_plus hg h0 hL he
  obtain ⟨sq,_⟩ := power_blocks_with_carry (by omega : 1 ≤ a) (at_low ch.1) ch.2.1
    le_rfl (Z:=middle a e) rfl
  have hz := word_middle (by omega) ch.1 ch.2.1
  have ht : p+q+g < a-1 := by omega
  have base := (tidy_clean ..).mpr (of_word hz (a-1))
  have up := sdigit_sub base ((tidy_clean ..).mpr (sq j (by omega))) ht
  have down := sdigit_sub base ((tidy_clean ..).mpr (sq g hg')) ht
  have b₁ := (sq j (by omega)).bit_le (p+q+g) ht
  have b₂ : 0 ≤ bit (middle a e+aa g*(lowBlock a e)^2) (p+q+g) :=
    Int.emod_nonneg _ (by decide)
  rw [add_sub_cancel_left,plus] at up
  rw [add_sub_cancel_left,minus] at down
  omega

end Sparse
end Erdos406Runs.Intervals.Long.Gap
