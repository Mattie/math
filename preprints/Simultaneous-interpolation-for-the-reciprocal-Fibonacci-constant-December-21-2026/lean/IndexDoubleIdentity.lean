module

public import IndexDoubleLaurent
public import IndexLaurentIdentity

@[expose] public section

noncomputable section
open MeasureScout LaurentPolynomial
namespace FibFrame
variable {R K : Type*} [CommRing R] [Field K] [CharZero K]
/-- Laurent identity for the two paths, with every height-step and
canonical normalization factor placed on the left. -/
theorem indexLaurentDouble_equal (f : R →+* K) (hf : Function.Injective f)
    (α β δ : Rˣ)
    (hα : (f α : K)^2 = f α + 1) (hβ : f β = 1-f α) (hδ : f δ = delta (f α))
    (hp : Function.Injective (fun m : ℕ => (α.map f.toMonoidHom)^m))
    (r D J H : ℕ) (hD : 1 ≤ D ∧ D ≤ 2*r) (hJ : 2 ≤ J ∧ J ≤ 16*r+1) (hH : H ≤ r) :
    (indexStrideManyLaurent α β δ r).scale
      (indexStrideDenLaurent α β δ r * indexDoubleDenLaurent α β δ r D H) =
      indexDoubleLaurent α β δ r D J H := by
  let n (k : ℕ) := 4*(k+14*r+2)
  let x (k : ℕ) := (α.map f.toMonoidHom)^(n k)
  have hx : Function.Injective x := by
    intro a b hab
    have e : n a = n b := hp hab
    dsimp [n] at e
    omega
  let P := (indexStrideManyLaurent α β δ r).scale
      (indexStrideDenLaurent α β δ r * indexDoubleDenLaurent α β δ r D H)
  let Q := indexDoubleLaurent α β δ r D J H
  have he (k : ℕ) : P.map (eval₂ f (x k)) = Q.map (eval₂ f (x k)) := by
    let m := n k
    have hm : 4 ∣ m := ⟨k+14*r+2,rfl⟩
    have hmr : 14*r+2 ≤ m := by dsimp [m,n]; omega
    let ev := IndexOrbitEval.ofUnits f α β δ m hα hβ hδ (by omega)
    let p := IndexPath.strideMany m (by omega) r
    let q := IndexPath.doubleCrossingRoute m r D J H (by omega) hD hJ hH hmr
    obtain ⟨hQ,hDen⟩ := indexDouble_orbit f α β δ hα hβ hδ m r D J H hm hD hJ hH hmr
    have hleft : P.map (eval₂ f (x k)) =
        (p.edge.map (Rat.castHom K)).scale ((p.den : K) * (q.den : K)⁻¹) := by
      change ((_ : Block R[T;T⁻¹]).scale (_ * _)).map
        (eval₂ f ((α.map f.toMonoidHom)^m)) = _
      rw [Block.map_scale, map_mul]
      exact congrArg₂ (fun M a => M.scale a)
        (indexStrideManyLaurent_orbit f α β δ m r ev hm)
        (congrArg₂ (· * ·) (indexStrideDenLaurent_orbit f α β δ m r ev hm) hDen)
    rw [hleft]
    apply Eq.trans _ (show Q.map (eval₂ f (x k)) = _ from hQ).symm
    rw [mul_comm (p.den : K), ← Block.scale_scale]
    have hcast := congrArg (Block.map (Rat.castHom K)) (indexPath_equal p q)
    rw [Block.map_scale, Block.map_scale] at hcast
    change (p.edge.map (Rat.castHom K)).scale (p.den : K) =
      (q.edge.map (Rat.castHom K)).scale (q.den : K) at hcast
    rw [hcast, Block.scale_scale, inv_mul_cancel₀ (by exact_mod_cast q.den_ne_zero), Block.scale_one]
  apply Block.ext_parts <;> apply FibonacciSpacing.laurent_eq_of_eval_eq f hf x hx <;> intro k
  · exact congrArg Block.a (he k)
  · exact congrArg Block.b (he k)
  · exact congrArg Block.c (he k)
  · exact congrArg Block.d (he k)

end FibFrame
