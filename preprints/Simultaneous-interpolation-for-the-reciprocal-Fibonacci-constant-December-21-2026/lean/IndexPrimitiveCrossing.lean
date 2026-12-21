module

public import IndexCoeffs
public import IndexDenUnits

@[expose] public section

noncomputable section
open scoped goldenRatio
open FibonacciSpacing
open Polynomial LaurentPolynomial

namespace FibFrame

private theorem indexGoldenFive : IsUnit (goldenPlus (5 : Packed.O)) := by
  rw [map_ofNat]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem indexCoeffReal_alpha : indexCoeffReal indexAlphaCoeff = φ := by
  rw [indexCoeffReal,indexCoeffMap_alpha]
  change (0 : ℤ) • (1 : ℝ) + (1 : ℤ) • φ = φ
  simp

theorem indexCoeffReal_beta : indexCoeffReal indexBetaCoeff = 1-φ := by
  rw [indexCoeffReal,indexCoeffMap_beta,Packed.beta,map_sub,map_one,← indexCoeffMap_alpha goldenPlus indexGoldenFive]
  exact congrArg (1 - ·) indexCoeffReal_alpha

theorem indexCoeffReal_delta : indexCoeffReal indexDeltaCoeff = delta φ := by
  rw [indexCoeffReal,indexCoeffMap_delta,indexDelta,map_sub,map_one,map_mul,map_ofNat,
    ← indexCoeffMap_alpha goldenPlus indexGoldenFive]
  exact congrArg (fun a => 2*a-1) indexCoeffReal_alpha

theorem indexLaurentPaths_equal_coeff (r i j : ℕ)
    (hi : 1 ≤ i ∧ i ≤ 12*r) (hj : 2 ≤ j ∧ j ≤ 16*r+1) :
    (indexStrideManyLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r).scale
      (indexStrideDenLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r *
        indexCrossingDenLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r j) =
      indexCrossingLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r i j := by
  apply indexLaurentPaths_equal indexCoeffReal indexCoeffReal_injective
  · rw [indexCoeffReal_alpha]
    exact Real.goldenRatio_sq
  · rw [indexCoeffReal_beta,indexCoeffReal_alpha]
  · rw [indexCoeffReal_delta,indexCoeffReal_alpha]
  · intro m n h
    apply (pow_right_strictMono₀ Real.one_lt_goldenRatio).injective
    have he := congrArg (fun u : ℝˣ => (u : ℝ)) h
    simp only [Units.val_pow_eq_pow_val,Units.coe_map] at he
    change indexCoeffReal indexAlphaCoeff ^ m = indexCoeffReal indexAlphaCoeff ^ n at he
    simpa only [indexCoeffReal_alpha] using he
  · exact hi
  · exact hj

variable {S E : Type*} [CommRing S] [Field E]

/-- The ordinary pair cancellation for the actual primitive transfer.
The remaining premises are only local rank/order tests and arithmetic
exclusions of overlaps on the chosen interval. -/
theorem indexPrimitiveCrossing
    (f : Packed.O →+* S) (hf : IsUnit (f 5)) (g : S →+* E) [IsLocalHom g]
    (x z : Sˣ) (d r i j : ℕ) (w : ℤ)
    (hi : 1 ≤ i ∧ i ≤ 12*r) (hj : 2 ≤ j ∧ j ≤ 16*r+1)
    (hz : orderOf z = 2*d) (hz' : orderOf (z.map g.toMonoidHom) = 2*d)
    (hzd : z^d = (-1 : Sˣ))
    (hq : f Packed.q = (z : S)^2)
    (hx : x^(2 : ℤ) = z^(-w))
    (ha : (2*(d : ℤ)) ∣ (6*w+2*i)) (hl : (2*(d : ℤ)) ∣ (8*w+2*j))
    (hD : ∀ u : ℕ, 0 < u → u ≤ 14*r → ¬ (2*(d : ℤ)) ∣ (7*w+2*u))
    (hC : ∀ u : ℤ, (j : ℤ)-2*r ≤ u → u < j → ¬ (2*(d : ℤ)) ∣ (7*w+2*u))
    (hG : ∀ k : ℕ, k < r → let w' := w+4*k
      (¬ (2*(d : ℤ)) ∣ (-2*w'-2)) ∧ (¬ (2*(d : ℤ)) ∣ (-2*w'-6)) ∧
        (¬ (2*(d : ℤ)) ∣ (-w'-((d : ℤ)+2))) ∧ (¬ (2*(d : ℤ)) ∣ (-w'-((d : ℤ)+4)))) :
    let α := indexAlphaCoeff.map (indexCoeffMap f hf).toMonoidHom
    indexBlockProduct (fun k =>
      Packed.primitiveMatrix.map (eval₂RingHom f (indexShift α x k : S))) r = indexZeroBlock := by
  let F := indexCoeffMap f hf
  let A := indexAlphaCoeff.map F.toMonoidHom
  let B := indexBetaCoeff.map F.toMonoidHom
  let D := indexDeltaCoeff.map F.toMonoidHom
  have hA : (A : S) = f Packed.alpha := indexCoeffMap_alpha f hf
  have hB : (B : S) = f Packed.beta := indexCoeffMap_beta f hf
  have hab : A*B = (-1 : Sˣ) := by
    apply Units.ext
    change (A : S)*(B : S) = -1
    rw [hA,hB,← map_mul,indexAlphaBeta,map_neg,map_one]
  have ht : A/B = z^(-2 : ℤ) := by
    have h : B/A = z^2 := by
      rw [indexRatio_eq_tau B A (by simpa [mul_comm] using hab)]
      apply Units.ext
      change -((B : S)^2) = (z : S)^2
      rw [hB,← hq,Packed.q,map_neg,map_pow]
    rw [show A/B=(B/A)⁻¹ by rw [inv_div], h, ← zpow_natCast, ← zpow_neg]
    rfl
  have hraw := indexLaurentPath_residue F indexAlphaCoeff indexBetaCoeff indexDeltaCoeff
    x z r i j d w hz ht hx ha hl
    (indexStrideDen_unit F g _ _ _ x z w d r hz' ht hx hD)
    (indexCrossingDen_unit F g _ _ _ x z w d r j hz' ht hx hC)
    (indexLaurentPaths_equal_coeff r i j hi hj)
  rw [indexStrideManyLaurent_residue F _ _ _ x hab r] at hraw
  let V := fun k => indexShift A x k
  let W := fun k => indexUnitValues A B D (V k)
  have hs (k : ℕ) (hk : k<r) : Packed.Specializes f (V k : S) (D : S) (W k) :=
    indexUnitValues_specializes f A B D (V k) hA hB
  have hd (k : ℕ) (hk : k<r) : IsUnit (W k).extra :=
    indexStrideValues_extra_unit F g _ _ _ x z k d w hab hz' ht hx
      (fun u hu hu' => hD (u+14*k) (by omega) (by omega))
  have hg (k : ℕ) (hk : k<r) : IsUnit
      (((V k : S)^4-f Packed.q)*((V k : S)^4-f Packed.q^3)*
        ((V k : S)^2+f Packed.q)*((V k : S)^2+f Packed.q^2)) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hG k hk
    rw [hq,← pow_mul,← pow_mul]
    exact indexCommonFactor_units g z (V k) d (w+4*k) hz' hzd
      (indexShift_squared A B x z hab w ht hx k) h₁ h₂ h₃ h₄
  obtain ⟨u,hu,he⟩ := indexPrimitiveProduct_factor f V D W r hs hg hd
  change indexBlockProduct (fun k => (W k).transfer) r = indexZeroBlock at hraw
  exact (indexBlock_scale_zero_iff _ _ hu).mp (he.symm.trans hraw)

end FibFrame
