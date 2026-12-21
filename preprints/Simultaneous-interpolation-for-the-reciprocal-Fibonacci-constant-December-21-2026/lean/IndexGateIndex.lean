module

public import IndexGateOrder
public import IndexDescent
public import IndexGolden

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates
open Packed FibonacciSpacing

variable {N : ℕ}

def indexPriorMul (b : Fin N → Cell) (i : Fin N) :
    AdjoinRoot (indexGate (b i)) →+ AdjoinRoot (indexGate (b i)) :=
  (Algebra.lmul ℤ (AdjoinRoot (indexGate (b i))) (AdjoinRoot.mk _ (indexPrior b i))).toAddMonoidHom

def indexDivided (b : Fin N → Cell) (i : Fin N) : AddSubgroup (AdjoinRoot (indexGate (b i))) :=
  (indexConditional b i).comap (indexPriorMul b i)

def indexNormResultant (b : Fin N → Cell) (i : Fin N) : ℕ :=
  (Algebra.norm ℤ (resultant (indexGate (b i)) (indexPrior b i))).natAbs

theorem indexPriorMul_inj {b : Fin N → Cell} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2) (i : Fin N) :
    Function.Injective (indexPriorMul b i) :=
  quotientMul_injective _ _ (monic (b i).1 (b i).2) (indexGate_det_ne hb hr i)

theorem indexConditional_factor {b : Fin N → Cell} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2)
    (hs : ∀ i j, i ≤ j → (b i).1.positive = (b j).1.positive →
      height (b i).1 (b i).2 ≤ height (b j).1 (b j).2) (i : Fin N) :
    (indexConditional b i).index = (indexDivided b i).index * indexNormResultant b i := by
  let a := indexPriorMul b i
  have hL : indexConditional b i ≤ a.range := by
    intro y hy
    obtain ⟨z,hz⟩ := indexConditional_range hb hr hs i y hy
    exact ⟨z,hz.symm⟩
  have hm : ((indexDivided b i).map a) = indexConditional b i := by
    rw [indexDivided,AddSubgroup.map_comap_eq,inf_of_le_right hL]
  rw [← hm,AddSubgroup.index_map_of_injective _ (indexPriorMul_inj hb hr i)]
  change _ = _ * indexNormResultant b i
  rw [indexNormResultant,← indexGate_resultant b i]
  congr 1
  exact quotientMul_index _ _ (monic (b i).1 (b i).2) (indexPriorMul_inj hb hr i)

theorem mem_indexDivided {b : Fin N → Cell} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2)
    (hs : ∀ i j, i ≤ j → (b i).1.positive = (b j).1.positive →
      height (b i).1 (b i).2 ≤ height (b j).1 (b j).2)
    (i : Fin N) (z : AdjoinRoot (indexGate (b i))) :
    z ∈ indexDivided b i ↔ ∃ A : O[X] × O[X], ∃ Y : O[X],
      (∀ j : Fin N, j < i → indexOutput b A j = 0) ∧
      indexPrior b i * Y = indexOut (b i) A ∧ AdjoinRoot.mk _ Y = z := by
  change (indexPriorMul b i) z ∈ indexConditional b i ↔ _
  rw [mem_indexConditional]
  constructor
  · rintro ⟨A,hA,hz⟩
    obtain ⟨Y,hY⟩ := indexOut_dvd hb hr hs i A hA
    refine ⟨A,Y,hA,hY.symm,indexPriorMul_inj hb hr i ?_⟩
    change AdjoinRoot.mk _ (indexPrior b i) * AdjoinRoot.mk _ Y = _
    rw [← map_mul,← hY]
    exact hz
  · rintro ⟨A,Y,hA,hY,rfl⟩
    refine ⟨A,hA,?_⟩
    change AdjoinRoot.mk _ (indexOut (b i) A) = AdjoinRoot.mk _ (indexPrior b i) * AdjoinRoot.mk _ Y
    rw [← map_mul,hY]

theorem indexCells_dvd (n : ℕ) (L : AddSubgroup
    ((b : (cells n : Type)) → AdjoinRoot (indexGate b.val)))
    (hL : ∀ y ∈ L, ∃ A : O[X] × O[X],
      y = fun b => AdjoinRoot.mk _ (indexOut b.val A))
    (extra : Fin (Fintype.card (cells n : Type)) → ℕ)
    (he : ∀ i, extra i ∣ (indexDivided (indexCells n) i).index) :
    (∏ i, extra i * indexNormResultant (indexCells n) i) ∣ L.index := by
  let e : ((b : (cells n : Type)) → AdjoinRoot (indexGate b.val)) ≃+
      ((i : Fin (Fintype.card (cells n : Type))) → AdjoinRoot (indexGate (indexCells n i))) :=
    { toEquiv := Equiv.piCongrLeft' (fun b : (cells n : Type) => AdjoinRoot (indexGate b.val)) (indexOrder n).symm
      map_add' := by intros; rfl }
  have hsub : L.map e.toAddMonoidHom ≤ (indexOutput (indexCells n)).range := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨A,hA⟩ := hL y hy
    exact ⟨A,by subst y; rfl⟩
  rw [← AddSubgroup.index_map_equiv L e]
  apply dvd_trans _ (AddSubgroup.index_dvd_of_le hsub)
  apply index_blocks_dvd
  intro i
  change extra i * indexNormResultant (indexCells n) i ∣ (indexConditional (indexCells n) i).index
  rw [indexConditional_factor (indexCells_inj n) (indexCells_allowed n) (indexCells_height n)]
  exact mul_dvd_mul_right (he i) _

end FibFrame.Gates
