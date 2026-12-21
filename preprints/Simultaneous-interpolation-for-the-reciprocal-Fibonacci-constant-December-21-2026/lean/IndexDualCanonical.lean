module

public import IndexFullDen
public import IndexDoubleRanges

@[expose] public section

noncomputable section
open TrivSqZeroExt
open scoped DualNumber BigOperators
namespace FibFrame

variable {S E : Type*} [CommRing S] [Field E]

def indexDualStrideValues (α β δ x : Sˣ) (k : ℕ) : Values S[ε] :=
  let f := (inlHom S S).toMonoidHom
  indexUnitValues (α.map f) (β.map f) (δ.map f)
    (indexShift (α.map f) (indexDualPoint x) k)

theorem indexDualStrideFib (α β δ x : Sˣ) (hab : α*β=(-1:Sˣ))
    (k i j : ℕ) :
    (indexDualStrideValues α β δ x k).fib i j =
      inl ((-1:S)^(i*k)) * indexFibUnit (α.map (inlHom S S).toMonoidHom)
        (β.map (inlHom S S).toMonoidHom) (δ.map (inlHom S S).toMonoidHom)
          (indexDualPoint x) i ((j : ℤ)+2*k*i) := by
  have h : (α.map (inlHom S S).toMonoidHom)*(β.map (inlHom S S).toMonoidHom) = (-1 : (S[ε])ˣ) := by
    rw [← map_mul,hab]
    apply Units.ext
    change (inlHom S S) (-1) = -1
    simp
  have H := congrArg (fun V : Values S[ε] => V.fib i j)
    (indexStrideValuesLaurent_residue (inlHom S S) α β δ (indexDualPoint x) h k)
  change _ = (indexDualStrideValues α β δ x k).fib i j at H
  rw [← H]
  change LaurentPolynomial.eval₂ (inlHom S S) (indexDualPoint x)
    (LaurentPolynomial.C ((-1:S)^(i*k)) * indexFibLaurent α β δ i ((j : ℤ)+2*k*i)) = _
  rw [map_mul,LaurentPolynomial.eval₂_C,indexFibLaurent_eval]
  rfl

/-- The full canonical slope-seven scalar has one simple zero, even if
that slot is one of the two extra factors of a raw transfer. -/
theorem indexDualCanonicalDen_simple
    (g : S →+* E) [IsLocalHom g] (α β δ x z : Sˣ) (hab : α*β=(-1:Sˣ))
    (d r D : ℕ) (w : ℤ) (hD : 1 ≤ D ∧ D ≤ 2*r)
    (hz : orderOf z = 2*d) (hz' : orderOf (z.map g.toMonoidHom) = 2*d)
    (ht : α/β=z^(-2 : ℤ)) (hx : x^(2 : ℤ)=z^(-w)) (hw : w=2*d-2*D)
    (h : ∀ u : ℕ, 0 < u → u ≤ 14*r → u ≠ 7*D → ¬ (2*(d : ℤ)) ∣ (7*w+2*u))
    (h14 : IsUnit (14 : S)) :
    let N := ∏ k ∈ Finset.range r, (indexDualStrideValues α β δ x k).denProd 14
    fst N=0 ∧ IsUnit (snd N) := by
  let k₀ := (7*D-1)/14
  let j₀ := (7*D-1)%14
  have hk : k₀ < r := by dsimp [k₀]; omega
  have hj : j₀ < 14 := by dsimp [j₀]; omega
  have heq : 7*D=j₀+1+14*k₀ := by dsimp [j₀,k₀]; omega
  let F := fun k j => (indexDualStrideValues α β δ x k).fib 7 (j+1)
  have hUnit (k j : ℕ) (hk : k < r) (hj : j < 14) (hne : j+1+14*k ≠ 7*D) :
      IsUnit (fst (F k j)) := by
    dsimp [F]
    rw [indexDualStrideFib α β δ x hab,fst_mul,fst_inl,indexDualFib_fst]
    apply IsUnit.mul (isUnit_one.neg.pow _)
    apply indexFibUnit_isUnit_of_rank g α β δ x z 7 _ w d hz' ht hx
    convert h (j+1+14*k) (by omega) (by omega) hne using 1; push_cast; ring
  have hzero : indexFibUnit α β δ x 7 (7*D) = 0 :=
    (indexFibUnit_rank_test α β δ x z 7 _ w d hz ht hx).mpr ⟨7,by omega⟩
  have heq' : ((j₀+1 : ℕ) : ℤ)+2*(k₀ : ℤ)*7=7*(D : ℤ) := by omega
  have hsl : fst (F k₀ j₀)=0 ∧ IsUnit (snd (F k₀ j₀)) := by
    let V (v : ℤ) := inl ((-1:S)^(7*k₀)) * indexFibUnit (α.map (inlHom S S).toMonoidHom)
      (β.map (inlHom S S).toMonoidHom) (δ.map (inlHom S S).toMonoidHom) (indexDualPoint x) 7 v
    have he : F k₀ j₀ = V (((j₀+1 : ℕ) : ℤ)+2*(k₀ : ℤ)*7) :=
      indexDualStrideFib α β δ x hab k₀ 7 (j₀+1)
    rw [he,heq']
    dsimp [V]
    have h' : (7 : ℤ)*D=((7*D : ℕ) : ℤ) := by push_cast; rfl
    rw [h']
    have hzero' := indexDualFib_fst α β δ x 7 (7*D)
    have hsimple := indexDual_fib_simple x α β δ (7*D) 7 hzero
      (by norm_num at h14 ⊢; exact h14) (by intro u; rfl)
    constructor
    · exact (congrArg (((-1:S)^(7*k₀)) * ·) (hzero'.trans hzero)).trans (mul_zero _)
    · simp only [zero_mul,add_zero]
      exact (isUnit_one.neg.pow _).mul hsimple
  have hsub := indexDualProduct_simple (F k₀) (Finset.range 14) j₀
    (Finset.mem_range.mpr hj) hsl.1 hsl.2
    (fun j hj' hne => hUnit k₀ j hk (Finset.mem_range.mp hj') (by omega))
  simp only [indexDenProd_prod]
  apply indexDualProduct_simple (fun k => ∏ j ∈ Finset.range 14,F k j)
    (Finset.range r) k₀ (Finset.mem_range.mpr hk) hsub.1 hsub.2
  intro k hk' hne
  change IsUnit (indexDualReduction (∏ j ∈ Finset.range 14,F k j))
  rw [map_prod]
  exact IsUnit.prod_iff.mpr (fun j hj' =>
    hUnit k j (Finset.mem_range.mp hk') (Finset.mem_range.mp hj') (by have hjlt := Finset.mem_range.mp hj'; omega))

end FibFrame
