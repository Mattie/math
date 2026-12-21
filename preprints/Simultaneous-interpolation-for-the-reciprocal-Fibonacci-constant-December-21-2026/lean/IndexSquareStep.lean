module

public import IndexPlusMiddleCredit

@[expose] public section

/- Divisibility from two successive zero products, before index descent. -/
set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates
open Packed FibonacciSpacing

variable {N : ℕ}

def IndexTwice (b : Fin N → Cell) (i : Fin N) (p e d : ℕ) (a : IndexLabel) : Prop :=
  ∀ (A : O[X] × O[X]) (Y : O[X]),
    (∀ j : Fin N, j < i → indexOutput b A j = 0) →
    indexPrior b i * Y = indexOut (b i) A →
    ∃ Q : O[X], IsUnit (indexEval p e d a Q) ∧
      Q * Y ∈ RingHom.ker (indexEval p e d a) ^ 2

private theorem row_scale (A : O[X] × O[X]) (M : Block O[X]) (c : O[X]) :
    indexRow (c*A.1,c*A.2) M = (c*(indexRow A M).1,c*(indexRow A M).2) := by
  apply Prod.ext <;> simp only [indexRow] <;> ring

theorem indexRow_zero_of_map {S : Type*} [CommRing S] (f : O[X] →+* S)
    (V : O[X] × O[X]) (T : Block O[X]) (h : T.map f = indexZeroBlock) :
    Prod.map f f (indexRow V T) = (0,0) := by
  rw [indexRow_map,h]
  simp [indexRow,indexZeroBlock]

theorem indexRow_square {S : Type*} [CommRing S] (f : O[X] →+* S)
    (V : O[X] × O[X]) (T : Block O[X]) (hV : Prod.map f f V = (0,0))
    (hT : T.map f = indexZeroBlock) (j : ℕ) :
    (indexRow V T).1 + (j:O[X]) * (indexRow V T).2 ∈ RingHom.ker f ^ 2 := by
  have h₁ : V.1 ∈ RingHom.ker f := RingHom.mem_ker.mpr (congrArg Prod.fst hV)
  have h₂ : V.2 ∈ RingHom.ker f := RingHom.mem_ker.mpr (congrArg Prod.snd hV)
  have ha : T.a ∈ RingHom.ker f := RingHom.mem_ker.mpr (congrArg Block.a hT)
  have hb : T.b ∈ RingHom.ker f := RingHom.mem_ker.mpr (congrArg Block.b hT)
  have hc : T.c ∈ RingHom.ker f := RingHom.mem_ker.mpr (congrArg Block.c hT)
  have hd : T.d ∈ RingHom.ker f := RingHom.mem_ker.mpr (congrArg Block.d hT)
  rw [sq]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_mul h₁ ha) (Ideal.mul_mem_mul h₂ hc))
    (Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.mul_mem_mul h₁ hb) (Ideal.mul_mem_mul h₂ hd)))

/-- Split the negative product at any height between two disjoint blocks.
The earlier polynomial factors have already been stripped at the split. -/
theorem indexTwice_of_split {p e d : ℕ} {b : Fin N → Cell} (i : Fin N) (a : IndexLabel)
    (k n : ℕ) (hK : k + n = height (b i).1 (b i).2)
    (P Q : O[X]) (hP : P ≠ 0) (hQ : IsUnit (indexEval p e d a Q)) (hPQ : P*Q = indexPrior b i)
    (hEarly : ∀ A : O[X] × O[X], (∀ j : Fin N, j < i → indexOutput b A j = 0) →
      ∃ V : O[X] × O[X], indexRow A (U (b i).1.positive k) = (P*V.1,P*V.2) ∧
        Prod.map (indexEval p e d a) (indexEval p e d a) V = (0,0))
    (hTail : (indexTail (b i).1.positive k n).map (indexEval p e d a) = indexZeroBlock) :
    IndexTwice b i p e d a := by
  intro A Y hA hY
  obtain ⟨V,hV,h₀⟩ := hEarly A hA
  refine ⟨Q,hQ,?_⟩
  let T := indexTail (b i).1.positive k n
  have hy : Q*Y = (indexRow V T).1 + (pick (b i).1 (b i).2:O[X])*(indexRow V T).2 := by
    apply mul_left_cancel₀ hP
    rw [← mul_assoc,hPQ,hY]
    unfold indexOut integralColumn
    rw [indexRow_choice,integralPath,← hK,indexU_factor,indexRow_mul,hV,row_scale]
    dsimp [T]
    ring
  rw [hy]
  exact indexRow_square _ V T h₀ hTail _

theorem indexTwice_short {p e d : ℕ} {b : Fin N → Cell} (hb : Function.Injective b)
    (hr : ∀ i, allowed (b i).1 (b i).2) (i : Fin N) (a : IndexLabel) (k t n : ℕ)
    (hK : k+t+n = height (b i).1 (b i).2)
    (hUnit : ∀ j ∈ indexEarlierHigh b i k, IsUnit (indexEval p e d a (indexGate (b j))))
    (hFirst : (indexTail (b i).1.positive k t).map (indexEval p e d a) = indexZeroBlock)
    (hLast : (indexTail (b i).1.positive (k+t) n).map (indexEval p e d a) = indexZeroBlock) :
    IndexTwice b i p e d a := by
  let P := ∏ j ∈ indexEarlierLow b i k, indexGate (b j)
  let Q := ∏ j ∈ indexEarlierHigh b i k, indexGate (b j)
  have hP : P.Monic := monic_prod_of_monic _ _ (fun j _ => monic (b j).1 (b j).2)
  have hQ : IsUnit (indexEval p e d a Q) := by
    rw [show Q = _ from rfl,map_prod]
    exact IsUnit.prod_iff.mpr hUnit
  refine indexTwice_of_split i a (k+t) n hK P Q hP.ne_zero hQ
    (indexEarlier_split b i k).symm ?_ hLast
  intro A hA
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := indexEarlierLow_row hb hr i k A hA
  have hw' : indexRow A (U (b i).1.positive k) = (P*v,P*w) := Prod.ext hv hw
  refine ⟨indexRow (v,w) (indexTail (b i).1.positive k t),?_,
      indexRow_zero_of_map _ _ _ hFirst⟩
  rw [indexU_factor,indexRow_mul,hw']
  exact row_scale (v,w) _ P

end FibFrame.Gates
