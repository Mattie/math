module

public import IndexDoubleRanges

@[expose] public section

noncomputable section
open LaurentPolynomial
namespace FibFrame

theorem indexStart_den_exclusions (d r D : ℕ) (w : ℤ)
    (hd : 100 ≤ d) (hD : D=1 ∨ D=2)
    (hr : (d:ℤ)+8*D-1 ≤ 16*r ∧ (16*r:ℤ) ≤ d+8*D+14)
    (hw : w=2*d-2*D) :
    (∀ u : ℕ, 0 < u → u ≤ 14*r → u ≠ 7*D →
        ¬ (2*(d : ℤ)) ∣ (7*w+2*u)) ∧
    (∀ u : ℤ, -2*(r : ℤ)+1 ≤ u → u ≤ 0 →
        ¬ (2*(d : ℤ)) ∣ (7*w+2*u)) := by
  refine ⟨?_,?_⟩
  · intro u hpos hle hne
    by_cases h : u<7*D
    · apply indexNoRankBetween d 6 _ (by omega) <;> omega
    · apply indexNoRankBetween d 7 _ (by omega) <;> omega
  · intro u hlow hupp
    apply indexNoRankBetween d 6 _ (by omega) <;> omega

theorem indexStart_g_exclusions (d r D : ℕ) (w : ℤ)
    (hd : 100 ≤ d) (hD : D=1 ∨ D=2)
    (hr : (d:ℤ)+8*D-1 ≤ 16*r ∧ (16*r:ℤ) ≤ d+8*D+14)
    (hw : w=2*d-2*D) :
    ∀ k : ℕ, k < r → let u := w+4*k
      (¬ (2*(d : ℤ)) ∣ (-2*u-2)) ∧ (¬ (2*(d : ℤ)) ∣ (-2*u-6)) ∧
        (¬ (2*(d : ℤ)) ∣ (-u-((d : ℤ)+2))) ∧ (¬ (2*(d : ℤ)) ∣ (-u-((d : ℤ)+4))) := by
  intro k hk
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · by_cases h : k=0
    · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
    · apply indexNoRankBetween d (-3) _ (by omega) <;> omega
  · by_cases h : k=0 ∧ D=2
    · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
    · apply indexNoRankBetween d (-3) _ (by omega) <;> omega
  · apply indexNoRankBetween d (-2) _ (by omega) <;> omega
  · apply indexNoRankBetween d (-2) _ (by omega) <;> omega

variable {R S : Type*} [CommRing R] [CommRing S]

/-- With final height already in place, the long block first enters the
invariant line at slope one and then kills the line at slope eight. -/
theorem indexStart_long_zero (f : R →+* S) (α β δ : Rˣ) (x z : Sˣ)
    (d r D : ℕ) (w : ℤ) (hd : 100 ≤ d) (_hD : D=1 ∨ D=2)
    (hr : (d:ℤ)+8*D-1 ≤ 16*r ∧ (16*r:ℤ) ≤ d+8*D+14)
    (hz : orderOf z = 2*d)
    (ht : (α.map f.toMonoidHom)/(β.map f.toMonoidHom)=z^(-2 : ℤ))
    (hx : x^(2 : ℤ)=z^(-w)) (hw : w=2*d-2*D) :
    (indexDoubleLaurentLong α β δ r D (8*D) r).map (eval₂ f x) = indexZeroBlock := by
  let p := d-1
  let q := 2*r-D
  have hqp : q < p := by dsimp [p,q]; omega
  have hpn : p < 16*r+1-8*D := by dsimp [p]; omega
  have hF := (indexFibUnit_rank_test (α.map f.toMonoidHom) (β.map f.toMonoidHom)
    (δ.map f.toMonoidHom) x z 6 (6*D) w d hz ht hx).mpr ⟨6,by omega⟩
  unfold indexDoubleLaurentLong
  rw [indexManyTLaurent_as_line f α β δ x _ _ _ hF]
  apply indexTLineProduct_zero_between _ _ _ _ _ p q hqp hpn
  · apply (indexFibUnit_rank_test _ _ _ x z 1 _ w d hz ht hx).mpr
    exact ⟨1,by dsimp [q]; omega⟩
  · apply (indexFibUnit_rank_test _ _ _ x z 8 _ w d hz ht hx).mpr
    exact ⟨9,by dsimp [p]; omega⟩

end FibFrame
