module

public import IndexShiftResidue
public import IndexResidue
public import IndexRankRanges

@[expose] public section

noncomputable section
open LaurentPolynomial Polynomial
namespace FibFrame

variable {R S E : Type*} [CommRing R] [CommRing S] [Field E]

theorem indexRatio_eq_tau (α β : Sˣ) (hab : α*β = (-1 : Sˣ)) :
    α / β = -(α^2) := by
  have h : (-α)*β=1 := by rw [neg_mul,hab,neg_neg]
  rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_left h, mul_neg, pow_two]

theorem indexShift_squared (α β x z : Sˣ) (hab : α*β = (-1 : Sˣ))
    (w : ℤ) (ht : α/β = z^(-2 : ℤ)) (hx : x^(2 : ℤ) = z^(-w)) (k : ℕ) :
    (indexShift α x k)^(2 : ℤ) = z ^ (-(w+4*k)) := by
  rw [indexRatio_eq_tau α β hab] at ht
  rw [indexShift, mul_zpow, ht, hx, ← zpow_natCast (z^(-2 : ℤ)) k, ← zpow_mul, ← zpow_mul,
    ← zpow_add]
  congr 1
  ring

theorem indexStrideManyLaurent_residue (f : R →+* S) (α β δ : Rˣ) (x : Sˣ)
    (hab : (α.map f.toMonoidHom)*(β.map f.toMonoidHom) = (-1 : Sˣ)) (n : ℕ) :
    (indexStrideManyLaurent α β δ n).map (LaurentPolynomial.eval₂ f x) =
      indexBlockProduct (fun i => (indexUnitValues (α.map f.toMonoidHom)
        (β.map f.toMonoidHom) (δ.map f.toMonoidHom) (indexShift (α.map f.toMonoidHom) x i)).transfer) n := by
  induction n with
  | zero => simp [indexStrideManyLaurent, indexBlockProduct]
  | succ n ih =>
    rw [indexStrideManyLaurent, Block.map_mul, Values.map_transfer,
      indexStrideValuesLaurent_residue f α β δ x hab n, ih, indexBlockProduct]

/-- Unit test for the twelve canonical denominator factors in a stride. -/
theorem indexStrideValues_den_unit (f : R →+* S) (g : S →+* E) [IsLocalHom g]
    (α β δ : Rˣ) (x z : Sˣ) (k d : ℕ) (w : ℤ)
    (hz : orderOf (z.map g.toMonoidHom) = 2*d)
    (ht : (α.map f.toMonoidHom)/(β.map f.toMonoidHom)=z^(-2 : ℤ))
    (hx : x^(2 : ℤ)=z^(-w))
    (h : ∀ u : ℕ, 0 < u → u ≤ 12 → ¬ (2*(d : ℤ)) ∣ (7*w+2*(u+14*k))) :
    IsUnit (LaurentPolynomial.eval₂ f x ((indexStrideValuesLaurent α β δ k).denProd 12)) := by
  rw [Values.map_den]
  have hDen (n : ℕ) (hn : n ≤ 12) :
      IsUnit (((indexStrideValuesLaurent α β δ k).map (LaurentPolynomial.eval₂ f x)).denProd n) := by
    induction n with
    | zero => simp [Values.denProd]
    | succ n ih =>
      rw [Values.denProd]
      apply IsUnit.mul _ (ih (by omega))
      change IsUnit (LaurentPolynomial.eval₂ f x
        (LaurentPolynomial.C ((-1 : R)^(7*k)) * indexFibLaurent α β δ 7 ((n+1 : ℕ)+2*k*7)))
      rw [map_mul, LaurentPolynomial.eval₂_C, indexFibLaurent_eval]
      apply IsUnit.mul ((isUnit_one.neg.pow _).map f)
      apply indexFibUnit_isUnit_of_rank g _ _ _ x z 7 _ w d hz ht hx
      convert h (n+1) (by omega) hn using 1; push_cast; ring
  exact hDen 12 le_rfl


/-- The final two slope-seven factors removed by primitive normalization
are controlled by the same rank interval as the ordinary denominator. -/
theorem indexStrideValues_extra_unit (f : R →+* S) (g : S →+* E) [IsLocalHom g]
    (α β δ : Rˣ) (x z : Sˣ) (k d : ℕ) (w : ℤ)
    (hab : (α.map f.toMonoidHom)*(β.map f.toMonoidHom) = (-1 : Sˣ))
    (hz : orderOf (z.map g.toMonoidHom) = 2*d)
    (ht : (α.map f.toMonoidHom)/(β.map f.toMonoidHom)=z^(-2 : ℤ))
    (hx : x^(2 : ℤ)=z^(-w))
    (h : ∀ u : ℕ, 12 < u → u ≤ 14 → ¬ (2*(d : ℤ)) ∣ (7*w+2*(u+14*k))) :
    IsUnit (indexUnitValues (α.map f.toMonoidHom) (β.map f.toMonoidHom)
      (δ.map f.toMonoidHom) (indexShift (α.map f.toMonoidHom) x k)).extra := by
  rw [← indexStrideValuesLaurent_residue f α β δ x hab k]
  have h₀ (u : ℕ) (h₁ : 12 < u) (h₂ : u ≤ 14) :
      IsUnit (((indexStrideValuesLaurent α β δ k).map (LaurentPolynomial.eval₂ f x)).fib 7 u) := by
    change IsUnit (LaurentPolynomial.eval₂ f x
      (LaurentPolynomial.C ((-1 : R)^(7*k)) * indexFibLaurent α β δ 7 ((u : ℤ)+2*k*7)))
    rw [map_mul, LaurentPolynomial.eval₂_C, indexFibLaurent_eval]
    apply IsUnit.mul ((isUnit_one.neg.pow _).map f)
    apply indexFibUnit_isUnit_of_rank g _ _ _ x z 7 _ w d hz ht hx
    convert h u h₁ h₂ using 1; ring
  exact (h₀ 13 (by omega) (by omega)).mul (h₀ 14 (by omega) (by omega))
end FibFrame
