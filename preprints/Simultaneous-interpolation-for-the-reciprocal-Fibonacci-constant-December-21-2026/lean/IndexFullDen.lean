module

public import IndexDualProduct
public import IndexProductResidue
public import IndexCoeffs
public import IndexDoubleIdentity

@[expose] public section

noncomputable section
open TrivSqZeroExt LaurentPolynomial
open scoped DualNumber BigOperators
namespace FibFrame

variable {R S : Type*} [CommRing R] [CommRing S]

theorem indexDenProd_prod (w : Values R) (n : ℕ) :
    w.denProd n = ∏ i ∈ Finset.range n, w.fib 7 (i+1) := by
  induction n with
  | zero => simp [Values.denProd]
  | succ n ih => rw [Values.denProd,ih,Finset.prod_range_succ,mul_comm]

theorem indexBlockScaledProduct (M : ℕ → Block R) (c : ℕ → R) (n : ℕ) :
    indexBlockProduct (fun i => (M i).scale (c i)) n =
      (indexBlockProduct M n).scale (∏ i ∈ Finset.range n,c i) := by
  induction n with
  | zero => simp [indexBlockProduct]
  | succ n ih => rw [indexBlockProduct,ih, Block.scale_mul, indexBlockProduct,
      Finset.prod_range_succ,mul_comm (c n)]

theorem indexStrideDenLaurent_residue (f : R →+* S) (α β δ : Rˣ) (x : Sˣ)
    (hab : (α.map f.toMonoidHom)*(β.map f.toMonoidHom) = (-1 : Sˣ)) (n : ℕ) :
    eval₂ f x (indexStrideDenLaurent α β δ n) =
      ∏ k ∈ Finset.range n,
        (indexUnitValues (α.map f.toMonoidHom) (β.map f.toMonoidHom) (δ.map f.toMonoidHom)
          (indexShift (α.map f.toMonoidHom) x k)).denProd 12 := by
  induction n with
  | zero => simp [indexStrideDenLaurent]
  | succ n ih => rw [indexStrideDenLaurent, map_mul,Values.map_den,ih,Finset.prod_range_succ,
      indexStrideValuesLaurent_residue f α β δ x hab n]

/-- This is the normalization before the double crossing’s derivative
test. The extracted extra factors reinstate denominator slots 13 and 14. -/
theorem indexStrideScale_fullDen (f : Packed.O →+* S) (y : ℕ → Sˣ) (δ : Sˣ)
    (V : ℕ → Values S) (n : ℕ)
    (hs : ∀ k, Packed.Specializes f (y k : S) (δ : S) (V k))
    (hg : ∀ k < n, IsUnit
      (((y k : S)^4-f Packed.q)*((y k : S)^4-f Packed.q^3)*
        ((y k : S)^2+f Packed.q)*((y k : S)^2+f Packed.q^2))) :
    ∃ u : S, IsUnit u ∧
      (indexBlockProduct (fun k => (V k).transfer) n).scale
        (∏ k ∈ Finset.range n, (V k).denProd 12) =
      (indexBlockProduct (fun k => Packed.primitiveMatrix.map (Polynomial.eval₂RingHom f (y k : S))) n).scale
        ((∏ k ∈ Finset.range n, (V k).denProd 14)*u) := by
  induction n with
  | zero => exact ⟨1,isUnit_one,by simp [indexBlockProduct]⟩
  | succ n ih =>
    have hh : ∀ k < n, IsUnit
        (((y k : S)^4-f Packed.q)*((y k : S)^4-f Packed.q^3)*
          ((y k : S)^2+f Packed.q)*((y k : S)^2+f Packed.q^2)) :=
      fun k hk => hg k (by omega)
    obtain ⟨u,hu,hu'⟩ := ih hh
    obtain ⟨v,hv,hv'⟩ := indexRaw_scaled_with_extra f (y n) δ (V n) (hs n) (hg n (by omega))
    refine ⟨v*u,hv.mul hu,?_⟩
    rw [Finset.prod_range_succ, indexBlockProduct,indexBlockProduct,hv',
      mul_comm (∏ k ∈ Finset.range n, (V k).denProd 12), ← Block.scale_mul, hu',
      Block.scale_scale,Block.scale_mul,Finset.prod_range_succ,← indexDenProd_fourteen (V n)]
    congr 1
    ring

end FibFrame
