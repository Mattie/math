module

public import IndexOrbitStep
public import IndexStride

@[expose] public section

noncomputable section
open MeasureScout LaurentPolynomial
namespace FibFrame

variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

theorem indexStrideValuesLaurent_orbit (f : R →+* K) (α β δ : Rˣ)
    (m k : ℕ) (heval : IndexOrbitEval f α β δ m) (hm : 4 ∣ m) :
    (indexStrideValuesLaurent α β δ k).map (eval₂ f ((α.map f.toMonoidHom)^m)) =
      (orbit (m+2*k)).map (Rat.castHom K) := by
  have hs (i : ℕ) : e (i*((m+2*k)/2)) = e (i*k) := by
    obtain ⟨m, rfl⟩ := hm
    rw [show (4*m+2*k)/2=2*m+k by omega, Nat.mul_add, e_add,
      show i*(2*m)=2*(i*m) by ring, e_twice, one_mul]
  have hidx (i j : ℕ) : ((i*(m+2*k)+j : ℕ) : ℤ) = (i : ℤ)*m+((j : ℤ)+2*k*i) := by
    push_cast
    ring
  unfold Values.map
  congr 1
  · funext i j
    rw [indexStrideValuesLaurent, orbit]
    change (eval₂ f ((α.map f.toMonoidHom)^m))
      (C ((-1 : R)^(i*k)) * indexFibLaurent α β δ i ((j : ℤ)+2*k*i)) =
      (↑(e (i*((m+2*k)/2)) * F (i*(m+2*k)+j) : ℚ) : K)
    rw [map_mul, eval₂_C, heval.fib _ _ _ (hidx i j), hs, Rat.cast_mul]
    simp [e]
  · funext i j
    rw [indexStrideValuesLaurent, orbit]
    change (eval₂ f ((α.map f.toMonoidHom)^m))
      (C ((-1 : R)^(i*k)) * indexLucLaurent α β i ((j : ℤ)+2*k*i)) =
      (↑(e (i*((m+2*k)/2)) * luc (i*(m+2*k)+j) : ℚ) : K)
    rw [map_mul, eval₂_C, heval.luc _ _ _ (hidx i j), hs, Rat.cast_mul]
    simp [e]

theorem indexStrideManyLaurent_orbit (f : R →+* K) (α β δ : Rˣ)
    (m r : ℕ) (heval : IndexOrbitEval f α β δ m) (hm : 4 ∣ m) :
    (indexStrideManyLaurent α β δ r).map (eval₂ f ((α.map f.toMonoidHom)^m)) =
      ((IndexPath.strideMany m (by omega) r).edge).map (Rat.castHom K) := by
  induction r with
  | zero => simp [indexStrideManyLaurent, IndexPath.strideMany, IndexPath.start]
  | succ r ih =>
    rw [indexStrideManyLaurent, Block.map_mul, Values.map_transfer,
      indexStrideValuesLaurent_orbit f α β δ m r heval hm, ← Values.map_transfer, ih]
    change _ = (((orbit (m+2*r)).transfer).mul
      (IndexPath.strideMany m (by omega) r).edge).map (Rat.castHom K)
    rw [Block.map_mul]

theorem indexStrideDenLaurent_orbit (f : R →+* K) (α β δ : Rˣ)
    (m r : ℕ) (heval : IndexOrbitEval f α β δ m) (hm : 4 ∣ m) :
    eval₂ f ((α.map f.toMonoidHom)^m) (indexStrideDenLaurent α β δ r) =
      ((IndexPath.strideMany m (by omega) r).den : K) := by
  induction r with
  | zero => simp [indexStrideDenLaurent, IndexPath.strideMany, IndexPath.start]
  | succ r ih =>
    rw [indexStrideDenLaurent, map_mul, Values.map_den,
      indexStrideValuesLaurent_orbit f α β δ m r heval hm, ← Values.map_den, ih]
    change (_ : K) = (((IndexPath.strideMany m (by omega) r).den *
      (orbit (m+2*r)).denProd 12 : ℚ) : K)
    simp only [Rat.cast_mul]
    rfl

end FibFrame
