module

public import IndexGateNest
public import IndexBlocks
public import IndexRemainder

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates
open Packed FibonacciSpacing

variable {N : ℕ}

def indexGate (b : Mode × ℕ) : O[X] := poly b.1 b.2

def indexOut (b : Mode × ℕ) (A : O[X] × O[X]) : O[X] :=
  A.1 * (integralColumn b.1 b.2).1 + A.2 * (integralColumn b.1 b.2).2

def indexOutput (b : Fin N → Mode × ℕ) : (O[X] × O[X]) →+
    (i : Fin N) → AdjoinRoot (indexGate (b i)) where
  toFun A i := AdjoinRoot.mk _ (indexOut (b i) A)
  map_zero' := by
    funext i
    change AdjoinRoot.mk (indexGate (b i)) (indexOut (b i) (0,0)) = 0
    simp [indexOut]
  map_add' := by
    intro A B
    funext i
    change AdjoinRoot.mk _ (indexOut (b i) (A+B)) = AdjoinRoot.mk _ (indexOut (b i) A) + AdjoinRoot.mk _ (indexOut (b i) B)
    rw [← map_add]
    congr 1
    simp only [indexOut,Prod.fst_add,Prod.snd_add,add_mul]
    abel

def indexEarlier (b : Fin N → Mode × ℕ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j < i ∧ (b j).1.positive = (b i).1.positive)

def indexPrior (b : Fin N → Mode × ℕ) (i : Fin N) : O[X] :=
  ∏ j ∈ indexEarlier b i, indexGate (b j)

theorem indexPrior_monic (b : Fin N → Mode × ℕ) (i : Fin N) :
    (indexPrior b i).Monic := monic_prod_of_monic _ _ (fun j _ => monic (b j).1 (b j).2)

theorem indexOut_dvd {b : Fin N → Mode × ℕ} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2)
    (hs : ∀ i j, i ≤ j → (b i).1.positive = (b j).1.positive →
      height (b i).1 (b i).2 ≤ height (b j).1 (b j).2)
    (i : Fin N) (A : O[X] × O[X])
    (hz : ∀ j : Fin N, j < i → indexOutput b A j = 0) :
    indexPrior b i ∣ indexOut (b i) A := by
  classical
  let s := (indexEarlier b i).image b
  have hh {a} (ha : a ∈ s) := Finset.mem_image.mp ha
  have hm {j} (hj : j ∈ indexEarlier b i) := (Finset.mem_filter.mp hj).2
  have hd := indexRow_product (A := A) (b i).1.positive (height (b i).1 (b i).2) s
    (by intro a ha; obtain ⟨j,_,rfl⟩ := hh ha; exact hr j)
    (by intro a ha; obtain ⟨j,hj,rfl⟩ := hh ha; exact (hm hj).2)
    (by intro a ha; obtain ⟨j,hj,rfl⟩ := hh ha; exact hs j i (hm hj).1.le (hm hj).2)
    (by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := hh ha
      exact AdjoinRoot.mk_eq_zero.mp (hz j (hm hj).1))
  have he : ∏ a ∈ s, poly a.1 a.2 = indexPrior b i :=
    Finset.prod_image (fun _ _ _ _ h => hb h)
  rw [he] at hd
  unfold indexOut integralColumn
  rw [indexRow_choice]
  exact dvd_add hd.1 (dvd_mul_of_dvd_right hd.2 _)

def indexConditional (b : Fin N → Mode × ℕ) (i : Fin N) :
    AddSubgroup (AdjoinRoot (indexGate (b i))) :=
  ((indexOutput b).range.comap (prefixZero i).subtype).map (prefixProjection i)

theorem mem_indexConditional (b : Fin N → Mode × ℕ) (i : Fin N)
    (y : AdjoinRoot (indexGate (b i))) : y ∈ indexConditional b i ↔
    ∃ A : O[X] × O[X], (∀ j : Fin N, j < i → indexOutput b A j = 0) ∧
      indexOutput b A i = y := by
  constructor
  · rintro ⟨v,⟨A,hA⟩,rfl⟩
    exact ⟨A,fun j hj => (congrFun hA j).trans (v.property j hj),congrFun hA i⟩
  · rintro ⟨A,hz,hy⟩
    exact ⟨⟨indexOutput b A, hz⟩,⟨A,rfl⟩,hy⟩

theorem indexConditional_range {b : Fin N → Mode × ℕ} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2)
    (hs : ∀ i j, i ≤ j → (b i).1.positive = (b j).1.positive →
      height (b i).1 (b i).2 ≤ height (b j).1 (b j).2)
    (i : Fin N) (y : AdjoinRoot (indexGate (b i))) (hy : y ∈ indexConditional b i) :
    ∃ z, y = AdjoinRoot.mk _ (indexPrior b i) * z := by
  obtain ⟨A,hz,rfl⟩ := (mem_indexConditional b i y).mp hy
  exact quotient_mul_range _ _ _ (indexOut_dvd hb hr hs i A hz)

end FibFrame.Gates
