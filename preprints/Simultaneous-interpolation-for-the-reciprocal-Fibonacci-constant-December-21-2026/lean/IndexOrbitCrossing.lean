module

public import IndexOrbitLoops
public import IndexOrbitStride
public import IndexLaurent

@[expose] public section

noncomputable section
open MeasureScout LaurentPolynomial
namespace FibFrame

variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

/-- The integral Laurent path agrees with the alternate rational path at
every sufficiently large orbit index divisible by four. -/
theorem indexCrossing_orbit (f : R →+* K) (α β δ : Rˣ)
    (hα : (f α : K)^2 = f α + 1) (hβ : f β = 1-f α) (hδ : f δ = delta (f α))
    (m r i j : ℕ) (hm : 4 ∣ m) (hi : 1 ≤ i ∧ i ≤ 12*r)
    (hj : 2 ≤ j ∧ j ≤ 16*r+1) (hmr : 14*r+2 ≤ m) :
    (indexCrossingLaurent α β δ r i j).map (eval₂ f ((α.map f)^m)) =
      (IndexPath.crossingRoute m r i j (by omega) hi hj hmr).edge.map (Rat.castHom K) ∧
    eval₂ f ((α.map f)^m) (indexCrossingDenLaurent α β δ r j) =
      (↑(IndexPath.crossingRoute m r i j (by omega) hi hj hmr).den : K)⁻¹ := by
  let ev := IndexOrbitEval.ofUnits f α β δ m hα hβ hδ (by omega)
  let A := 6*m
  let H := m/2
  let a := (i : ℤ)-1
  let t₁ := -a
  let t₂ := t₁+(j : ℤ)-2
  let t₃ := t₂-(12*(r : ℤ)-i)
  let t₄ := t₃-2*(r : ℤ)
  let T₁ := m-(i-1)
  let T₂ := T₁+(j-2)
  let T₃ := T₂-(12*r-i)
  let T₄ := T₃-2*r
  let A' := A+12*r
  have ha : 2 ∣ A' := by dsimp [A',A]; omega
  have H₁ : IndexOffsetState m 0 0 t₁ A H T₁ := by
    constructor <;> dsimp [t₁,a,A,H,T₁] <;> omega
  have H₂ : IndexOffsetState m a 0 t₁ (A+(i-1)) H T₁ := by
    constructor <;> dsimp [t₁,a,A,H,T₁] <;> omega
  have H₃ : IndexOffsetState m a 0 t₂ (A+(i-1)) H T₂ := by
    constructor <;> dsimp [t₁,t₂,a,A,H,T₁,T₂] <;> omega
  have H₄ : IndexOffsetState m i 0 t₃ (A+i) H T₃ := by
    constructor <;> dsimp [t₁,t₂,t₃,a,A,H,T₁,T₂,T₃] <;> omega
  have H₅ : IndexOffsetState m (12*(r : ℤ)) 0 t₄ A' H T₄ := by
    constructor <;> dsimp [t₁,t₂,t₃,t₄,a,A,A',H,T₁,T₂,T₃,T₄] <;> omega
  have H₆ : IndexOffsetState m (12*(r : ℤ)) r t₄ A' (H+r) T₄ := by
    constructor <;> dsimp [t₁,t₂,t₃,t₄,a,A,A',H,T₁,T₂,T₃,T₄]; omega
  have P₁ := indexManyFixedLALaurent_orbit f α β δ m A H T₁ 0 0 t₁ ev hm H₁ (i-1)
  have P₂ := indexManyTLaurent_orbit f α β δ m (A+(i-1)) H T₁ a 0 t₁ ev hm H₂ (j-2)
  have P₃ := indexStepALaurent_orbit f α β δ m (A+(i-1)) H T₂ a 0 t₂ hα hβ hδ hm H₃
  have P₄ := indexManyFixedLALaurent_orbit f α β δ m (A+i) H T₃ i 0 t₃ ev hm H₄ (12*r-i)
  have P₅ := indexManyFixedLHLaurent_orbit f α β δ m A' H T₄ (12*(r : ℤ)) 0 t₄ ev hm H₅ ha r
  have P₆ := indexManyTLaurent_orbit f α β δ m A' (H+r) T₄ (12*(r : ℤ)) r t₄
    ev hm H₆ (16*r+1-j)
  have D := indexHeightDenLaurent_orbit f α β δ m A' H T₄ (12*(r : ℤ)) 0 t₄ ev hm H₅ ha r
  rw [show t₁+((i-1 : ℕ) : ℤ)=0 by dsimp [t₁,a]; omega] at P₁
  rw [show t₃+((12*r-i : ℕ) : ℤ)=t₂ by dsimp [t₃]; omega] at P₄
  rw [show t₄+2*(r : ℤ)=t₃ by dsimp [t₄]; omega] at P₅ D
  constructor
  · simp only [indexCrossingLaurent, IndexPath.crossingRoute, IndexPath.trans,
      IndexPath.reindex_edge, Block.map_mul, IndexPath.stepA]
    exact (congrArg₂ Block.mul (congrArg₂ Block.mul P₆ P₅)
      (congrArg₂ Block.mul P₄ (congrArg₂ Block.mul (congrArg₂ Block.mul P₃ P₂) P₁))).trans
      (by simp only [indexBlock_mul_assoc]; rfl)
  · simp only [indexCrossingDenLaurent, IndexPath.crossingRoute, IndexPath.trans,
      IndexPath.reindex_den, indexManyT_den, indexManyFixedLA_den, IndexPath.stepA, mul_one, one_mul]
    rw [show (j : ℤ)-1-12*(r : ℤ)=t₃ by dsimp [t₁,t₂,t₃,a]; ring]
    exact D

end FibFrame
