module

public import IndexProductResidue
public import IndexGUnit

@[expose] public section

noncomputable section
open LaurentPolynomial
namespace FibFrame

variable {R S E : Type*} [CommRing R] [CommRing S] [Field E]

theorem indexHeightDen_unit (f : R →+* S) (g : S →+* E) [IsLocalHom g]
    (α β δ : Rˣ) (x z : Sˣ) (a h t w : ℤ) (d n : ℕ)
    (hz : orderOf (z.map g.toMonoidHom) = 2*d)
    (ht : (α.map f.toMonoidHom)/(β.map f.toMonoidHom)=z^(-2 : ℤ))
    (hx : x^(2 : ℤ)=z^(-w))
    (hUnits : ∀ u : ℤ, a+t-2*n+1 ≤ u → u ≤ a+t → ¬ (2*(d : ℤ)) ∣ (7*w+2*u)) :
    IsUnit (LaurentPolynomial.eval₂ f x (indexHeightDenLaurent α β δ a h t n)) := by
  have hb (h' t' : ℤ) (hn : ¬ (2*(d : ℤ)) ∣ (7*w+2*(a+t'+1))) :
      IsUnit (LaurentPolynomial.eval₂ f x (indexBackCoeffLaurent α β δ a h' t')) := by
    rw [indexBackCoeffLaurent, map_mul, eval₂_C, indexFibLaurent_eval]
    exact ((Units.isUnit _).map f).mul
      (indexFibUnit_isUnit_of_rank g _ _ _ x z 7 _ w d hz ht hx hn)
  induction n generalizing h t with
  | zero => simp [indexHeightDenLaurent]
  | succ n ih =>
    rw [indexHeightDenLaurent, map_mul, map_mul]
    exact (ih (h+1) (t-2) (fun u hl hr => hUnits u (by omega) (by omega))).mul
      ((hb h (t-2) (hUnits _ (by omega) (by omega))).mul
        (hb h (t-1) (hUnits _ (by omega) (by omega))))

theorem indexCrossingDen_unit (f : R →+* S) (g : S →+* E) [IsLocalHom g]
    (α β δ : Rˣ) (x z : Sˣ) (w : ℤ) (d r j : ℕ)
    (hz : orderOf (z.map g.toMonoidHom) = 2*d)
    (ht : (α.map f.toMonoidHom)/(β.map f.toMonoidHom)=z^(-2 : ℤ))
    (hx : x^(2 : ℤ)=z^(-w))
    (h : ∀ u : ℤ, (j : ℤ)-2*r ≤ u → u < j → ¬ (2*(d : ℤ)) ∣ (7*w+2*u)) :
    IsUnit (LaurentPolynomial.eval₂ f x (indexCrossingDenLaurent α β δ r j)) := by
  unfold indexCrossingDenLaurent
  refine indexHeightDen_unit f g α β δ x z (12*(r : ℤ)) 0 ((j : ℤ)-1-12*(r : ℤ)) w d r hz ht hx ?_
  intro u hl hr
  exact h u (by omega) (by omega)

theorem indexStrideDen_unit (f : R →+* S) (g : S →+* E) [IsLocalHom g]
    (α β δ : Rˣ) (x z : Sˣ) (w : ℤ) (d r : ℕ)
    (hz : orderOf (z.map g.toMonoidHom) = 2*d)
    (ht : (α.map f.toMonoidHom)/(β.map f.toMonoidHom)=z^(-2 : ℤ))
    (hx : x^(2 : ℤ)=z^(-w))
    (h : ∀ u : ℕ, 0 < u → u ≤ 14*r → ¬ (2*(d : ℤ)) ∣ (7*w+2*u)) :
    IsUnit (LaurentPolynomial.eval₂ f x (indexStrideDenLaurent α β δ r)) := by
  induction r with
  | zero => simp [indexStrideDenLaurent]
  | succ r ih =>
    rw [indexStrideDenLaurent,map_mul]
    exact (ih (fun u h₁ h₂ => h u h₁ (by omega))).mul
      (indexStrideValues_den_unit f g α β δ x z r d w hz ht hx
        (fun u h₁ h₂ => by
          have hh := h (u+14*r) (by omega) (by omega)
          exact_mod_cast hh))

end FibFrame
