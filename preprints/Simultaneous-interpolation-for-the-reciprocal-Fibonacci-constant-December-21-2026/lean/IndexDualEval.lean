module

public import IndexDualCanonical

@[expose] public section

noncomputable section
open Polynomial LaurentPolynomial TrivSqZeroExt
open scoped DualNumber
namespace FibFrame

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Laurent evaluation respects a subsequent coefficient and point map. -/
theorem indexLaurent_eval_comp (f : R →+* S) (g : S →+* T) (x : Sˣ) :
    g.comp (LaurentPolynomial.eval₂ f x) = LaurentPolynomial.eval₂ (g.comp f) (x.map g.toMonoidHom) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : R[X]))
  apply RingHom.ext
  intro P
  change g (LaurentPolynomial.eval₂ f x (toLaurent P)) =
    LaurentPolynomial.eval₂ (g.comp f) (x.map g.toMonoidHom) (toLaurent P)
  rw [LaurentPolynomial.eval₂_toLaurent,LaurentPolynomial.eval₂_toLaurent,Polynomial.hom_eval₂]
  rfl

theorem indexLaurent_dual_fst (f : R →+* S) (x : Sˣ) (P : R[T;T⁻¹]) :
    fst (LaurentPolynomial.eval₂ ((inlHom S S).comp f) (indexDualPoint x) P) =
      LaurentPolynomial.eval₂ f x P := by
  have he := indexLaurent_eval_comp ((inlHom S S).comp f) (indexDualReduction (R := S))
    (indexDualPoint x)
  rw [indexDualPoint_fst] at he
  have hF : (indexDualReduction (R := S)).comp ((inlHom S S).comp f) = f := by
    ext a
    rfl
  rw [hF] at he
  exact DFunLike.congr_fun he P

theorem indexLaurent_dual_block_fst (f : R →+* S) (x : Sˣ) (P : Block R[T;T⁻¹]) :
    (P.map (LaurentPolynomial.eval₂ ((inlHom S S).comp f) (indexDualPoint x))).map indexDualReduction =
      P.map (LaurentPolynomial.eval₂ f x) := by
  apply Block.ext_parts <;> apply indexLaurent_dual_fst

theorem indexShift_dual_fst (α x : Sˣ) (k : ℕ) :
    (indexShift (α.map (inlHom S S).toMonoidHom) (indexDualPoint x) k).map
        indexDualReduction.toMonoidHom = indexShift α x k := by
  simp only [indexShift,map_mul,map_pow,indexDualPoint_fst]
  have he : ((-(α.map (inlHom S S).toMonoidHom ^ 2))).map
      indexDualReduction.toMonoidHom = -(α^2) := by
    apply Units.ext
    rfl
  rw [he]

end FibFrame
