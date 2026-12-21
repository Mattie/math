module

public import IndexOrbitCrossing
public import IndexLaurentTransport

@[expose] public section

noncomputable section
open MeasureScout LaurentPolynomial
namespace FibFrame

variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

theorem IndexPath.den_ne_zero {s t : IndexState} (P : IndexPath s t) : P.den ≠ 0 := by
  intro hz
  have h := P.identity 1 0
  rw [hz, mul_zero, zero_smul] at h
  have ht := (smul_right_inj t.k_ne).mp
    ((smul_zero t.k : t.k • (0 : ℚ × ℚ) = 0).trans h)
  have ha : Q t.a t.h t.t = 0 := (congrArg Prod.fst ht).symm
  have hb : Q t.a t.h (t.t+1) = 0 := (congrArg Prod.snd ht).symm
  exact wr_ne t.a t.h t.t (by simp [wr,ha,hb])

/-- Laurent identity for the two paths, with every height-step and
canonical normalization factor placed on the left. -/
theorem indexLaurentPaths_equal (f : R →+* K) (hf : Function.Injective f)
    (α β δ : Rˣ)
    (hα : (f α : K)^2 = f α + 1) (hβ : f β = 1-f α) (hδ : f δ = delta (f α))
    (hp : Function.Injective (fun m : ℕ => (α.map f.toMonoidHom)^m))
    (r i j : ℕ) (hi : 1 ≤ i ∧ i ≤ 12*r) (hj : 2 ≤ j ∧ j ≤ 16*r+1) :
    (indexStrideManyLaurent α β δ r).scale
      (indexStrideDenLaurent α β δ r * indexCrossingDenLaurent α β δ r j) =
      indexCrossingLaurent α β δ r i j := by
  let n (k : ℕ) := 4*(k+14*r+2)
  let x (k : ℕ) := (α.map f.toMonoidHom)^(n k)
  have hx : Function.Injective x := by
    intro a b hab
    have e : n a = n b := hp hab
    dsimp [n] at e
    omega
  let P := (indexStrideManyLaurent α β δ r).scale
      (indexStrideDenLaurent α β δ r * indexCrossingDenLaurent α β δ r j)
  let Q := indexCrossingLaurent α β δ r i j
  have he (k : ℕ) : P.map (eval₂ f (x k)) = Q.map (eval₂ f (x k)) := by
    let m := n k
    have hm : 4 ∣ m := ⟨k+14*r+2,rfl⟩
    have hmr : 14*r+2 ≤ m := by dsimp [m,n]; omega
    let ev := IndexOrbitEval.ofUnits f α β δ m hα hβ hδ (by omega)
    let p := IndexPath.strideMany m (by omega) r
    let q := IndexPath.crossingRoute m r i j (by omega) hi hj hmr
    obtain ⟨hQ,hD⟩ := indexCrossing_orbit f α β δ hα hβ hδ m r i j hm hi hj hmr
    have hleft : P.map (eval₂ f (x k)) =
        (p.edge.map (Rat.castHom K)).scale ((p.den : K) * (q.den : K)⁻¹) := by
      change ((_ : Block R[T;T⁻¹]).scale (_ * _)).map
        (eval₂ f ((α.map f.toMonoidHom)^m)) = _
      rw [Block.map_scale, map_mul]
      exact congrArg₂ (fun M a => M.scale a)
        (indexStrideManyLaurent_orbit f α β δ m r ev hm)
        (congrArg₂ (· * ·) (indexStrideDenLaurent_orbit f α β δ m r ev hm) hD)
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
