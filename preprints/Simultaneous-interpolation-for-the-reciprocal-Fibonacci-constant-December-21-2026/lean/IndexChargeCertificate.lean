module

public import IndexRootSlice
public import IndexGateCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass FibonacciSpacing
open scoped BigOperators
namespace FibFrame.Gates
open Packed

variable {N : ℕ}

def indexEarlierLow (b : Fin N → Cell) (i : Fin N) (k : ℕ) : Finset (Fin N) :=
  (indexEarlier b i).filter (fun j => height (b j).1 (b j).2 ≤ k)

def indexEarlierHigh (b : Fin N → Cell) (i : Fin N) (k : ℕ) : Finset (Fin N) :=
  (indexEarlier b i).filter (fun j => k < height (b j).1 (b j).2)

theorem indexEarlier_split (b : Fin N → Cell) (i : Fin N) (k : ℕ) :
    indexPrior b i = (∏ j ∈ indexEarlierLow b i k, indexGate (b j)) *
      (∏ j ∈ indexEarlierHigh b i k, indexGate (b j)) := by
  have hh : indexEarlier b i = indexEarlierLow b i k ∪ indexEarlierHigh b i k := by
    ext j
    simp only [indexEarlierLow,indexEarlierHigh,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun hj => (le_or_gt (height (b j).1 (b j).2) k).elim
      (fun h => Or.inl ⟨hj,h⟩) (fun h => Or.inr ⟨hj,h⟩),
      fun h => h.elim And.left And.left⟩
  have hd : Disjoint (indexEarlierLow b i k) (indexEarlierHigh b i k) := by
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    exact ((Finset.mem_filter.mp h₂).2.not_ge (Finset.mem_filter.mp h₁).2)
  unfold indexPrior
  rw [hh,Finset.prod_union hd]

theorem indexEarlierLow_row {b : Fin N → Cell} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2) (i : Fin N) (k : ℕ) (A : O[X] × O[X])
    (hA : ∀ j : Fin N, j < i → indexOutput b A j = 0) :
    let P := ∏ j ∈ indexEarlierLow b i k, indexGate (b j)
    let Z := indexRow A (U (b i).1.positive k)
    P ∣ Z.1 ∧ P ∣ Z.2 := by
  classical
  let s := (indexEarlierLow b i k).image b
  have hh {a} (ha : a ∈ s) := Finset.mem_image.mp ha
  have hm {j} (hj : j ∈ indexEarlierLow b i k) :
      (j < i ∧ (b j).1.positive = (b i).1.positive) ∧ height (b j).1 (b j).2 ≤ k :=
    ⟨(Finset.mem_filter.mp ((Finset.mem_filter.mp hj).1)).2,(Finset.mem_filter.mp hj).2⟩
  have hd := indexRow_product (A := A) (b i).1.positive k s
    (by intro a ha; obtain ⟨j,_,rfl⟩ := hh ha; exact hr j)
    (by intro a ha; obtain ⟨j,hj,rfl⟩ := hh ha; exact (hm hj).1.2)
    (by intro a ha; obtain ⟨j,hj,rfl⟩ := hh ha; exact (hm hj).2)
    (by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := hh ha
      exact AdjoinRoot.mk_eq_zero.mp (hA j (hm hj).1.1))
  have hP : ∏ a ∈ s, poly a.1 a.2 = ∏ j ∈ indexEarlierLow b i k, indexGate (b j) :=
    Finset.prod_image (fun _ _ _ _ h => hb h)
  rwa [hP] at hd

theorem indexGate_charge_short {p e d : ℕ} {b : Fin N → Cell}
    (hb : Function.Injective b) (hr : ∀ i, allowed (b i).1 (b i).2)
    (i : Fin N) (a : IndexLabel) (k n : ℕ)
    (hH : k+n = height (b i).1 (b i).2)
    (hRoot : indexEval p e d a (indexGate (b i)) = 0)
    (hTail : (indexTail (b i).1.positive k n).map (indexEval p e d a) = indexZeroBlock)
    (hUnit : ∀ j ∈ indexEarlierHigh b i k, IsUnit (indexEval p e d a (indexGate (b j)))) :
    IndexCharged b i p e d a := by
  refine ⟨hRoot,?_⟩
  intro A Y hA hY
  let P := ∏ j ∈ indexEarlierLow b i k, indexGate (b j)
  let Q := ∏ j ∈ indexEarlierHigh b i k, indexGate (b j)
  have hP : P.Monic := monic_prod_of_monic _ _ (fun j _ => monic (b j).1 (b j).2)
  have hQ : IsUnit (indexEval p e d a Q) := by
    rw [show Q = _ from rfl,map_prod]
    exact IsUnit.prod_iff.mpr hUnit
  have hh : integralPath (b i).1 (b i).2 =
      (U (b i).1.positive k).mul (indexTail (b i).1.positive k n) := by
    rw [integralPath,← hH,indexU_factor]
  apply indexShort_charge _ A _ _ P Q (pick (b i).1 (b i).2)
    (indexEarlierLow_row hb hr i k A hA) hTail hQ hP.ne_zero Y
  rw [← indexEarlier_split,← hh,hY]
  rfl

private theorem indexRow_map_zero {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : R × R) (M : Block R)
    (h : f (indexRow A M).1 = 0 ∧ f (indexRow A M).2 = 0) :
    indexRow (Prod.map f f A) (M.map f) = (0,0) :=
  (indexRow_map f A M).symm.trans (Prod.ext h.1 h.2)

private theorem indexOut_eval_zero {S : Type*} [CommRing S] (f : O[X] →+* S)
    (b : Cell) (A : O[X] × O[X])
    (h : indexRow (Prod.map f f A) ((integralPath b.1 b.2).map f) = (0,0)) :
    f (indexOut b A) = 0 := by
  have hh := (indexRow_map f A (integralPath b.1 b.2)).trans h
  have h₁ : f (indexRow A (integralPath b.1 b.2)).1 = 0 := congrArg Prod.fst hh
  have h₂ : f (indexRow A (integralPath b.1 b.2)).2 = 0 := congrArg Prod.snd hh
  unfold indexOut integralColumn
  rw [indexRow_choice,map_add,map_mul,h₁,h₂,mul_zero,add_zero]

theorem indexGate_charge_middle {p e d : ℕ} {b : Fin N → Cell}
    (hr : ∀ i, allowed (b i).1 (b i).2) (i j : Fin N) (hji : j < i)
    (a : IndexLabel)
    (hRoot : indexEval p e d a (indexGate (b i)) = 0)
    (hEarlier : indexEval p e d a (indexGate (b j)) = 0)
    (hUnit : ∀ k ∈ indexEarlier b i, IsUnit (indexEval p e d a (indexGate (b k))))
    (M : Block (IndexRootRing p e d))
    (hM : (integralPath (b i).1 (b i).2).map (indexEval p e d a) = M.adj)
    (hCross : M.mul ((integralPath (b j).1 (b j).2).map (indexEval p e d a)) = indexZeroBlock)
    (hPivot : ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
      ∃ k l : Fin 2, IsUnit (((integralPath (b j).1 (b j).2).map
        (g.comp (indexEval p e d a))).mat k l)) :
    IndexCharged b i p e d a := by
  refine ⟨hRoot,?_⟩
  intro A Y hA hY
  let f := indexEval p e d a
  have hUnit' : IsUnit (f (indexPrior b i)) := by
    unfold indexPrior
    rw [map_prod]
    exact IsUnit.prod_iff.mpr hUnit
  apply hUnit'.mul_right_eq_zero.mp
  rw [← map_mul,hY]
  obtain ⟨h₁,h₂⟩ := indexRow_vanish_of_output (hr j) (AdjoinRoot.mk_eq_zero.mp (hA j hji))
  have hEarlier' : indexRow (Prod.map f f A) ((integralPath (b j).1 (b j).2).map f) = (0,0) :=
    indexRow_map_zero f _ _ ⟨by simpa [show f (poly (b j).1 (b j).2) = 0 from hEarlier] using map_dvd f h₁,
      by simpa [show f (poly (b j).1 (b j).2) = 0 from hEarlier] using map_dvd f h₂⟩
  apply indexEqZero_of_locals
  intro S _ _ g
  let F := g.comp f
  change F (indexOut (b i) A) = 0
  apply indexOut_eval_zero F
  have he : (integralPath (b i).1 (b i).2).map F = (M.map g).adj := by
    rw [← Block.map_map,hM,Block.map_adj]
  have hc : (M.map g).mul ((integralPath (b j).1 (b j).2).map F) = indexZeroBlock := by
    rw [← Block.map_map,← Block.map_mul,hCross]
    simp [indexZeroBlock,Block.map]
  have ha : indexRow (Prod.map F F A) ((integralPath (b j).1 (b j).2).map F) = (0,0) := by
    rw [← Block.map_map]
    change indexRow (Prod.map g g (Prod.map f f A)) (((integralPath (b j).1 (b j).2).map f).map g) = _
    rw [← indexRow_map]
    rw [hEarlier']
    simp
  obtain ⟨k,l,hu⟩ := hPivot S g
  rw [he]
  exact indexMiddle_charge _ _ _ k l hu hc ha

end FibFrame.Gates
