module

public import IntegralMatrix
public import Index

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin Function FibonacciPrimary FibonacciSpacing
namespace FibFrame.Gates
open Packed
variable {k n J : ℕ} {u v : ℤ}
abbrev GateOutput (n : ℕ) := (b : (cells n : Type)) → AdjoinRoot (indexGate b.val)
abbrev TestOutput (n : ℕ) := Fin (gridCount n) → O

def powerCoordinates (b : Cell) :
    AdjoinRoot (indexGate b) ≃ₗ[O] (Fin (poly b.1 b.2).natDegree → O) :=
  (AdjoinRoot.powerBasisAux' (monic b.1 b.2)).equivFun

theorem mk_coordinates (b : Cell) (p : O[X]) (i : Fin (poly b.1 b.2).natDegree) :
    powerCoordinates b (AdjoinRoot.mk _ p) i = (p %ₘ indexGate b).coeff i := by
  change (AdjoinRoot.modByMonicHom (monic b.1 b.2) (AdjoinRoot.mk _ p)).coeff i = _
  rw [AdjoinRoot.modByMonicHom_mk]
  rfl

def gateProj (n J : ℕ) : (Target n J → O) →+ GateOutput n where
  toFun y b := (powerCoordinates b.val).symm fun i => y (.inl (.inl ⟨b,i⟩))
  map_zero' := funext fun b => map_zero (powerCoordinates b.val).symm
  map_add' x y := funext fun b => map_add (powerCoordinates b.val).symm
    (fun i => x (.inl (.inl ⟨b,i⟩))) (fun i => y (.inl (.inl ⟨b,i⟩)))

def sampleProj (n J : ℕ) : (Target n J → O) →+ TestOutput n where
  toFun y j := y (.inl (.inr j))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem proj_onto (n J : ℕ) : Surjective ((gateProj n J).prod (sampleProj n J)) := by
  rintro ⟨a,b⟩
  let y : Target n J → O := Sum.elim (Sum.elim
    (fun s : GateCoord n => powerCoordinates s.1.val (a s.1) s.2) b) 0
  refine ⟨y,Prod.ext ?_ ?_⟩
  · change gateProj n J y = a
    funext i
    change (powerCoordinates i.val).symm (powerCoordinates i.val (a i)) = a i
    exact (powerCoordinates i.val).symm_apply_apply (a i)
  · change sampleProj n J y = b
    rfl

theorem gateProj_val {A : Matrix (Target n J) (Source k) O} {c : ℕ}
    (h : A.map goldenOrderIncl = (c:GoldenField) • fieldMatrix n J u v k)
    (x : Source k → O) (b : (cells n : Type)) :
    gateProj n J (A.mulVec x) b =
      AdjoinRoot.mk _ (indexOut b.val (input ((c:O) • x))) := by
  apply (powerCoordinates b.val).injective
  change powerCoordinates b.val ((powerCoordinates b.val).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [mk_coordinates]
  exact finite_row h x (.inl ⟨b,i⟩)

theorem sampleProj_val {A : Matrix (Target n J) (Source k) O} {c : ℕ}
    (h : A.map goldenOrderIncl = (c:GoldenField) • fieldMatrix n J u v k)
    (x : Source k → O) (j : Fin (gridCount n)) :
    sampleProj n J (A.mulVec x) j =
      sampleOut (gridStart n+j.val) u v (input ((c:O) • x)) := finite_row h x (.inr j)

theorem gateProj_zero {A : Matrix (Target n J) (Source k) O} {c : ℕ}
    (h : A.map goldenOrderIncl = (c:GoldenField) • fieldMatrix n J u v k)
    {x : Source k → O} (hx : gateProj n J (A.mulVec x) = 0) :
    ∀ b ∈ cells n, gateCondition (input ((c:O) • x)) b := by
  intro b hb
  have he := congrFun hx ⟨b,hb⟩
  rw [gateProj_val h] at he
  exact (AdjoinRoot.mk_eq_zero.mp he)

theorem index_finite_dvd {D : Type} [AddCommGroup D] (F : D →+ (Target n J → O))
    {r s : ℕ} (hr : r ∣ ((gateProj n J).comp F).range.index)
    (hs : s ∣ (((sampleProj n J).comp F).comp ((gateProj n J).comp F).ker.subtype).range.index) :
    r*s ∣ F.range.index := by
  have hd := AddSubgroup.index_map_dvd F.range (proj_onto n J)
  have he : F.range.map ((gateProj n J).prod (sampleProj n J)) =
      (((gateProj n J).comp F).prod ((sampleProj n J).comp F)).range := by
    exact (AddMonoidHom.range_comp ((gateProj n J).prod (sampleProj n J)) F).symm
  rw [he,index_range_prod] at hd
  exact (mul_dvd_mul hr hs).trans hd

end FibFrame.Gates
