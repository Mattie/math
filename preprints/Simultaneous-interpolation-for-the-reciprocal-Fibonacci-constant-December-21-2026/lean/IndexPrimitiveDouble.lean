module

public import IndexDualEval
public import IndexPrimitiveCrossing
public import IndexDoubleLong

@[expose] public section

noncomputable section
open FibonacciSpacing Polynomial LaurentPolynomial TrivSqZeroExt
open scoped goldenRatio DualNumber BigOperators
namespace FibFrame

theorem indexLaurentDouble_equal_coeff (r D J H : ℕ)
    (hD : 1 ≤ D ∧ D ≤ 2*r) (hJ : 2 ≤ J ∧ J ≤ 16*r+1) (hH : H ≤ r) :
    (indexStrideManyLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r).scale
      (indexStrideDenLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r *
        indexDoubleDenLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r D H) =
      indexDoubleLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r D J H := by
  apply indexLaurentDouble_equal indexCoeffReal indexCoeffReal_injective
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
  · exact hD
  · exact hJ
  · exact hH

variable {S E : Type*} [CommRing S] [Field E]

/-- The double crossing at 7d/8 followed by d. One slope-seven
normalization is a simple zero, while two separate alternate-path
blocks are zero. Evaluation in dual numbers keeps the full residue
precision through cancellation. -/
theorem indexPrimitiveDoublePair
    (f : Packed.O →+* S) (hf : IsUnit (f 5)) (g : S →+* E) [IsLocalHom g]
    (x z : Sˣ) (d r D J H : ℕ) (w : ℤ)
    (hd : 100 ≤ d) (hD : D ≤ 2*r ∧ 2*r ≤ D+1)
    (hJ : 2 ≤ J ∧ J ≤ 17 ∧ (J : ℤ)=8*D-d)
    (hH : D=2*H+20 ∨ D=2*H+21) (hw : w=2*d-2*D)
    (hz : orderOf z = 2*d) (hz' : orderOf (z.map g.toMonoidHom) = 2*d)
    (hzd : z^d = (-1 : Sˣ)) (hq : f Packed.q = (z : S)^2)
    (hx : x^(2 : ℤ) = z^(-w)) (h14 : IsUnit (14 : S)) :
    let α := indexAlphaCoeff.map (indexCoeffMap f hf).toMonoidHom
    indexBlockProduct (fun k =>
      Packed.primitiveMatrix.map (Polynomial.eval₂RingHom f (indexShift α x k : S))) r = indexZeroBlock := by
  let f₀ := indexCoeffMap f hf
  let A := indexAlphaCoeff.map f₀.toMonoidHom
  let B := indexBetaCoeff.map f₀.toMonoidHom
  let Δ := indexDeltaCoeff.map f₀.toMonoidHom
  have hA : (A : S) = f Packed.alpha := indexCoeffMap_alpha f hf
  have hB : (B : S) = f Packed.beta := indexCoeffMap_beta f hf
  have hab : A*B = (-1 : Sˣ) := by
    apply Units.ext
    change (A:S)*(B:S) = -1
    rw [hA,hB,← map_mul,indexAlphaBeta,map_neg,map_one]
  have ht : A/B = z^(-2 : ℤ) := by
    have h : B/A = z^2 := by
      rw [indexRatio_eq_tau B A (by simpa [mul_comm] using hab)]
      apply Units.ext
      change -((B:S)^2) = (z:S)^2
      rw [hB,← hq,Packed.q,map_neg,map_pow]
    rw [show A/B=(B/A)⁻¹ by rw [inv_div], h,← zpow_natCast,← zpow_neg]
    rfl
  obtain ⟨hstd,halt₀,halt₁⟩ := indexDouble_den_exclusions d r D H J w hd hD hJ hH hw
  let f' := (inlHom S S).comp f
  let f₁ := (inlHom S S).comp f₀
  let y := indexDualPoint x
  let A₁ := A.map (inlHom S S).toMonoidHom
  let B₁ := B.map (inlHom S S).toMonoidHom
  let Δ₁ := Δ.map (inlHom S S).toMonoidHom
  have hab₁ : A₁*B₁ = (-1 : (S[ε])ˣ) := by
    change A.map (inlHom S S).toMonoidHom * B.map (inlHom S S).toMonoidHom = _
    rw [← map_mul,hab]
    apply Units.ext
    change (inlHom S S) (-1) = -1
    simp
  let E := LaurentPolynomial.eval₂ f₁ y
  let P := indexStrideManyLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r
  let W := fun k => indexDualStrideValues A B Δ x k
  let V := fun k => indexShift A₁ y k
  let Q := indexDoubleLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r D J H
  let C := indexDoubleDenLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r D H
  let N := indexStrideDenLaurent indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r
  have hid := indexLaurentDouble_equal_coeff r D J H (by omega) (by omega) (by omega)
  have hcast : (P.map E).scale (E N * E C) = Q.map E := by
    have hh := congrArg (Block.map E) hid
    rw [Block.map_scale,map_mul] at hh
    exact hh
  have hC : IsUnit (E C) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (fst (LaurentPolynomial.eval₂ ((inlHom S S).comp f₀) (indexDualPoint x) C))
    rw [indexLaurent_dual_fst]
    unfold C indexDoubleDenLaurent
    rw [map_mul]
    exact (indexHeightDen_unit f₀ g _ _ _ x z 0 0 0 w d H hz' ht hx
      (by intro u h₁ h₂; exact halt₀ u (by omega) (by omega))).mul
      (indexHeightDen_unit f₀ g _ _ _ x z (6*(D : ℤ)) H
        (-2*(H : ℤ)-6*(D : ℤ)+16*(r : ℤ)) w d (r-H) hz' ht hx
        (by intro u h₁ h₂; exact halt₁ u (by omega) (by omega)))
  have hRaw : P.map E = indexBlockProduct (fun k => (W k).transfer) r :=
    indexStrideManyLaurent_residue f₁ _ _ _ y hab₁ r
  have hDen : E N = ∏ k ∈ Finset.range r, (W k).denProd 12 :=
    indexStrideDenLaurent_residue f₁ _ _ _ y hab₁ r
  have hs (k : ℕ) : Packed.Specializes f' (V k : S[ε]) (Δ₁ : S[ε]) (W k) :=
    indexUnitValues_specializes f' A₁ B₁ Δ₁ (V k) (by exact congrArg (inlHom S S) hA)
      (by exact congrArg (inlHom S S) hB)
  have hg (k : ℕ) (hk : k<r) : IsUnit
      (((V k : S[ε])^4-f' Packed.q)*((V k : S[ε])^4-f' Packed.q^3)*
        ((V k : S[ε])^2+f' Packed.q)*((V k : S[ε])^2+f' Packed.q^2)) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    have hg' := indexDouble_g_exclusions d r D J w hd hD hJ hw k hk
    have hy : fst (V k : S[ε]) = (indexShift A x k : S) :=
      congrArg (fun u : Sˣ => (u : S)) (indexShift_dual_fst A x k)
    have hg₀ := indexCommonFactor_units g z (indexShift A x k) d (w+4*k) hz' hzd
      (indexShift_squared A B x z hab w ht hx k) hg'.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2
    simp only [fst_mul,fst_sub,fst_add,fst_pow,f',RingHom.comp_apply,inlHom_apply,fst_inl]
    rw [hy,hq,← pow_mul,← pow_mul]
    exact hg₀
  obtain ⟨u,hu,hscale⟩ := indexStrideScale_fullDen f' V Δ₁ W r hs hg
  let P' := indexBlockProduct (fun k =>
    Packed.primitiveMatrix.map (Polynomial.eval₂RingHom f' (V k : S[ε]))) r
  let F := ∏ k ∈ Finset.range r, (W k).denProd 14
  have hfirst := indexDualCanonicalDen_simple g A B Δ x z hab d r D w (by omega) hz hz'
    ht hx hw hstd h14
  have hnorm := indexDual_mul_simple_of_unit _ _ hfirst.1 hfirst.2 (hu.mul hC)
  let Z₁ := (indexDoubleLaurentLong indexAlphaCoeff indexBetaCoeff indexDeltaCoeff r D J H).map E
  let Z₂ := (indexDoubleLaurentZeroEdge indexAlphaCoeff indexBetaCoeff indexDeltaCoeff D J H).map E
  have hZ₁ : Z₁.map indexDualReduction = indexZeroBlock := by
    rw [show Z₁ = _ from rfl,indexLaurent_dual_block_fst]
    exact indexDoubleLong_zero f₀ _ _ _ x z r D J H d w hz ht hx hw (by omega) (by omega)
      (by omega) (by omega)
  have hZ₂ : Z₂.map indexDualReduction = indexZeroBlock := by
    rw [show Z₂ = _ from rfl,indexLaurent_dual_block_fst]
    apply indexBlock_mat_injective
    unfold indexDoubleLaurentZeroEdge
    have hzM : (indexZeroBlock (S := S)).mat = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hzM]
    apply indexStepALaurent_zero
    · apply (indexFibUnit_rank_test A B Δ x z 6 _ w d hz ht hx).mpr
      exact ⟨6,by omega⟩
    · apply (indexFibUnit_rank_test A B Δ x z 8 _ w d hz ht hx).mpr
      exact ⟨7,by omega⟩
  have hzero : (Q.map E) = indexZeroBlock := by
    have hz := indexDual_two_zeros Z₁ Block.eye Z₂ hZ₁ hZ₂
    have hEye : Z₁.mul Block.eye = Z₁ := by
      cases Z₁
      simp [Block.mul,Block.eye]
    rw [hEye] at hz
    simp only [Q,indexDoubleLaurent,Block.map_mul]
    rw [← indexBlock_mul_assoc Z₁ Z₂,hz,indexBlock_zero_mul,indexBlock_mul_zero]
  have he : P'.scale (F*(u*E C)) = indexZeroBlock := by
    rw [hRaw,hDen,mul_comm,← Block.scale_scale,hscale,Block.scale_scale] at hcast
    exact (by convert hcast.trans hzero using 2; ring)
  have hp₀ : P'.map indexDualReduction = indexZeroBlock := by
    have hz := indexDual_two_zeros Z₁ Block.eye Z₂ hZ₁ hZ₂
    exact indexDual_simple_normalization P' Z₁ Block.eye Z₂ _ hnorm.1 hnorm.2
      hZ₁ hZ₂ (he.trans hz.symm)
  have hm (n : ℕ) : (indexBlockProduct (fun k =>
      Packed.primitiveMatrix.map (Polynomial.eval₂RingHom f' (V k : S[ε]))) n).map
        indexDualReduction =
      indexBlockProduct (fun k => Packed.primitiveMatrix.map
        (Polynomial.eval₂RingHom f (indexShift A x k : S))) n := by
    induction n with
    | zero => simp [indexBlockProduct]
    | succ n ih =>
      rw [indexBlockProduct,Block.map_mul,indexBlockProduct,ih]
      have hval := congrArg (fun u : Sˣ => (u : S)) (indexShift_dual_fst A x n)
      congr 1
      apply Block.ext_parts <;>
        simp only [Block.map, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂,
          indexDualReduction,f'] <;> rfl
  exact (hm r).symm.trans hp₀

end FibFrame
