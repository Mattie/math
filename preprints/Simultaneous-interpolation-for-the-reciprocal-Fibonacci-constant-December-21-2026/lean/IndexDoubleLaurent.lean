module

public import IndexOrbitCrossing
public import IndexDoubleSchedule

@[expose] public section

noncomputable section
open MeasureScout LaurentPolynomial
namespace FibFrame
variable {R K : Type*} [CommRing R] [Field K] [CharZero K]

def indexDoubleLaurentEarly (α β δ : Rˣ) (D J H : ℕ) : Block R[T;T⁻¹] :=
  let t₀ := -2*(H : ℤ)
  let t₁ := t₀-(6*(D : ℤ)-1)
  let a₁ := 6*(D : ℤ)-1
  (indexManyTLaurent α β δ a₁ H t₁ (J-2)).mul
    ((indexManyFixedLALaurent α β δ 0 H t₀ (6*D-1)).mul
      (indexManyFixedLHLaurent α β δ 0 0 0 H))

def indexDoubleLaurentZeroEdge (α β δ : Rˣ) (D J H : ℕ) : Block R[T;T⁻¹] :=
  indexStepALaurent α β δ (6*(D : ℤ)-1) H (-2*(H : ℤ)-(6*(D : ℤ)-1)+(J : ℤ)-2)

def indexDoubleLaurentLong (α β δ : Rˣ) (r D J H : ℕ) : Block R[T;T⁻¹] :=
  indexManyTLaurent α β δ (6*(D : ℤ)) H (-2*(H : ℤ)-(6*(D : ℤ)-1)+(J : ℤ)-2)
    (16*r+1-J)

def indexDoubleLaurentLate (α β δ : Rˣ) (r D H : ℕ) : Block R[T;T⁻¹] :=
  let t₃ := -2*(H : ℤ)-6*(D : ℤ)+16*(r : ℤ)
  let t₄ := t₃-2*((r : ℤ)-H)
  (indexManyFixedLALaurent α β δ (6*(D : ℤ)) r t₄ (12*r-6*D)).mul
    (indexManyFixedLHLaurent α β δ (6*(D : ℤ)) H t₃ (r-H))

def indexDoubleLaurent (α β δ : Rˣ) (r D J H : ℕ) : Block R[T;T⁻¹] :=
  (indexDoubleLaurentLate α β δ r D H).mul
    ((indexDoubleLaurentLong α β δ r D J H).mul
      ((indexDoubleLaurentZeroEdge α β δ D J H).mul (indexDoubleLaurentEarly α β δ D J H)))

def indexDoubleDenLaurent (α β δ : Rˣ) (r D H : ℕ) : R[T;T⁻¹] :=
  indexHeightDenLaurent α β δ 0 0 0 H *
    indexHeightDenLaurent α β δ (6*(D : ℤ)) H (-2*(H : ℤ)-6*(D : ℤ)+16*(r : ℤ)) (r-H)

theorem indexDouble_orbit (f : R →+* K) (α β δ : Rˣ)
    (hα : (f α : K)^2 = f α + 1) (hβ : f β = 1-f α) (hδ : f δ = delta (f α))
    (m r D J H : ℕ) (hm : 4 ∣ m) (hD : 1 ≤ D ∧ D ≤ 2*r)
    (hJ : 2 ≤ J ∧ J ≤ 16*r+1) (hH : H ≤ r) (hmr : 14*r+2 ≤ m) :
    (indexDoubleLaurent α β δ r D J H).map (eval₂ f ((α.map f)^m)) =
      (IndexPath.doubleCrossingRoute m r D J H (by omega) hD hJ hH hmr).edge.map (Rat.castHom K) ∧
    eval₂ f ((α.map f)^m) (indexDoubleDenLaurent α β δ r D H) =
      (↑(IndexPath.doubleCrossingRoute m r D J H (by omega) hD hJ hH hmr).den : K)⁻¹ := by
  let ev := IndexOrbitEval.ofUnits f α β δ m hα hβ hδ (by omega)
  let A := 6*m
  let B := m/2
  let A₁ := A+(6*D-1)
  let A₂ := A+6*D
  let a₁ := 6*(D : ℤ)-1
  let a₂ := 6*(D : ℤ)
  let t₀ := -2*(H : ℤ)
  let t₁ := t₀-a₁
  let t₂ := t₁+(J : ℤ)-2
  let t₃ := t₂+(16*(r : ℤ)+1-J)
  let t₄ := t₃-2*((r : ℤ)-H)
  let t₅ := t₄-(12*(r : ℤ)-6*D)
  let T₀ := m-2*H
  let T₁ := T₀-(6*D-1)
  let T₂ := T₁+(J-2)
  let T₃ := T₂+(16*r+1-J)
  let T₄ := T₃-2*(r-H)
  let T₅ := T₄-(12*r-6*D)
  have ha : 2 ∣ A := by dsimp [A]; omega
  have ha₂ : 2 ∣ A₂ := by dsimp [A₂,A]; omega
  have hs₀ : IndexOffsetState m 0 0 t₀ A B T₀ := by
    constructor <;> dsimp [A,B,t₀,T₀] <;> omega
  have hs₁ : IndexOffsetState m 0 H t₁ A (B+H) T₁ := by
    constructor <;> dsimp [A,B,t₀,t₁,a₁,T₀,T₁] <;> omega
  have hs₂ : IndexOffsetState m a₁ H t₁ A₁ (B+H) T₁ := by
    constructor <;> dsimp [A,A₁,B,t₀,t₁,a₁,T₀,T₁] <;> omega
  have hs₃ : IndexOffsetState m a₁ H t₂ A₁ (B+H) T₂ := by
    constructor <;> dsimp [A,A₁,B,t₀,t₁,t₂,a₁,T₀,T₁,T₂] <;> omega
  have hs₄ : IndexOffsetState m a₂ H t₂ A₂ (B+H) T₂ := by
    constructor <;> dsimp [A,A₂,B,t₀,t₁,t₂,a₁,a₂,T₀,T₁,T₂]; omega
  have hs₅ : IndexOffsetState m a₂ H t₄ A₂ (B+H) T₄ := by
    constructor <;> dsimp [A,A₂,B,t₀,t₁,t₂,t₃,t₄,a₁,a₂,T₀,T₁,T₂,T₃,T₄]; omega
  have hs₆ : IndexOffsetState m a₂ r t₅ A₂ (B+r) T₅ := by
    constructor <;> dsimp [A,A₂,B,t₀,t₁,t₂,t₃,t₄,t₅,a₁,a₂,T₀,T₁,T₂,T₃,T₄,T₅]; omega
  have P₀ := indexManyFixedLHLaurent_orbit f α β δ m A B T₀ 0 0 t₀ ev hm hs₀ ha H
  have P₁ := indexManyFixedLALaurent_orbit f α β δ m A (B+H) T₁ 0 H t₁ ev hm hs₁ (6*D-1)
  have P₂ := indexManyTLaurent_orbit f α β δ m A₁ (B+H) T₁ a₁ H t₁ ev hm hs₂ (J-2)
  have P₃ := indexStepALaurent_orbit f α β δ m A₁ (B+H) T₂ a₁ H t₂ hα hβ hδ hm hs₃
  have P₄ := indexManyTLaurent_orbit f α β δ m A₂ (B+H) T₂ a₂ H t₂ ev hm hs₄ (16*r+1-J)
  have P₅ := indexManyFixedLHLaurent_orbit f α β δ m A₂ (B+H) T₄ a₂ H t₄ ev hm hs₅ ha₂ (r-H)
  have P₆ := indexManyFixedLALaurent_orbit f α β δ m A₂ (B+r) T₅ a₂ r t₅ ev hm hs₆ (12*r-6*D)
  have U := indexHeightDenLaurent_orbit f α β δ m A B T₀ 0 0 t₀ ev hm hs₀ ha H
  have V := indexHeightDenLaurent_orbit f α β δ m A₂ (B+H) T₄ a₂ H t₄ ev hm hs₅ ha₂ (r-H)
  rw [show t₀+2*(H : ℤ)=0 by dsimp [t₀]; ring] at P₀ U
  rw [show t₁+((6*D-1 : ℕ) : ℤ)=t₀ by dsimp [t₁,a₁]; omega] at P₁
  rw [show t₄+2*((r-H : ℕ) : ℤ)=t₃ by dsimp [t₄]; omega] at P₅ V
  rw [show t₅+((12*r-6*D : ℕ) : ℤ)=t₄ by dsimp [t₅]; omega] at P₆
  have h₃ : -2*(H : ℤ)-6*(D : ℤ)+16*(r : ℤ)=t₃ := by dsimp [t₀,t₁,t₂,t₃,a₁]; ring
  constructor
  · simp only [indexDoubleLaurent,indexDoubleLaurentEarly,indexDoubleLaurentLong,
      indexDoubleLaurentLate,indexDoubleLaurentZeroEdge,h₃,IndexPath.doubleCrossingRoute,
      IndexPath.trans,IndexPath.reindex_edge,Block.map_mul,IndexPath.stepA]
    exact (congrArg₂ Block.mul (congrArg₂ Block.mul P₆ P₅)
      (congrArg₂ Block.mul P₄ (congrArg₂ Block.mul P₃
        (congrArg₂ Block.mul P₂ (congrArg₂ Block.mul P₁ P₀))))).trans
      (by simp only [indexBlock_mul_assoc]; rfl)
  · simp only [indexDoubleDenLaurent,h₃,map_mul,IndexPath.doubleCrossingRoute,IndexPath.trans,
      IndexPath.reindex_den,indexManyT_den,indexManyFixedLA_den,IndexPath.stepA,mul_one,one_mul]
    refine (congrArg₂ (· * ·) U V).trans ?_
    simp only [Rat.cast_mul,mul_inv_rev,mul_comm]
    rfl

end FibFrame
