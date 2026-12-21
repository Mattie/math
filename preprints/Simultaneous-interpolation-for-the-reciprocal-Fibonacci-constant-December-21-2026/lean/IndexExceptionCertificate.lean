module

public import IndexEarlierCases

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates
open Packed FibonacciSpacing

theorem indexTail_add (pos : Bool) (k a b : ℕ) :
    indexTail pos k (a+b) = (indexTail pos k a).mul (indexTail pos (k+a) b) := by
  induction b with
  | zero => simp [indexTail]
  | succ b ih =>
    rw [Nat.add_succ,indexTail,indexTail,ih,Block.mul_assoc,Nat.add_assoc]

variable {N : ℕ}

theorem indexGate_charge_exception {p e d : ℕ} {b : Fin N → Cell}
    (hb : Function.Injective b) (hr : ∀ i, allowed (b i).1 (b i).2)
    (i j : Fin N) (s : IndexLabel) (k a c : ℕ)
    (hJ : j ∈ indexEarlierHigh b i k)
    (hI : k+(a+c) = height (b i).1 (b i).2)
    (hH : k+a = height (b j).1 (b j).2)
    (hRoot : indexEval p e d s (indexGate (b i)) = 0)
    (hEarlier : indexEval p e d s (indexGate (b j)) = 0)
    (hTail : (indexTail (b i).1.positive k (a+c)).map (indexEval p e d s) = indexZeroBlock)
    (hDouble : (indexGate (b j))^2 ∣ (indexTail (b i).1.positive k a).det)
    (hUnit : ∀ l ∈ (indexEarlierHigh b i k).erase j,
      IsUnit (indexEval p e d s (indexGate (b l))))
    (hPivot : ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
      ∃ k' l : Fin 2, IsUnit (((indexTail (b i).1.positive k a).map
        (g.comp (indexEval p e d s))).mat k' l)) :
    IndexCharged b i p e d s := by
  refine ⟨hRoot,?_⟩
  intro A Y hA hY
  classical
  let B := U (b i).1.positive k
  let L := indexTail (b i).1.positive k a
  let T := indexTail (b i).1.positive (k+a) c
  let P := ∏ l ∈ indexEarlierLow b i k, indexGate (b l)
  let Q := ∏ l ∈ (indexEarlierHigh b i k).erase j, indexGate (b l)
  let H := indexGate (b j)
  let f := indexEval p e d s
  have hJ' := (Finset.mem_filter.mp ((Finset.mem_filter.mp hJ).1)).2
  have hP : P.Monic := monic_prod_of_monic _ _ (fun l _ => monic (b l).1 (b l).2)
  have hQ : IsUnit (f Q) := by
    rw [show Q = _ from rfl,map_prod]
    exact IsUnit.prod_iff.mpr hUnit
  have hCP : IsCoprime (inclPoly H) (inclPoly P) := by
    rw [show P = _ from rfl,map_prod]
    apply IsCoprime.prod_right
    intro l hl
    apply gate_coprime (hr j) (hr l)
    by_contra! he
    have hjl := hb (Prod.ext he.1 he.2)
    subst l
    exact (Finset.mem_filter.mp hJ).2.not_ge (Finset.mem_filter.mp hl).2
  have hh : integralPath (b i).1 (b i).2 = (B.mul L).mul T := by
    rw [integralPath,← hI,indexU_factor,indexTail_add,← Block.mul_assoc]
  have hh' : integralPath (b j).1 (b j).2 = B.mul L := by
    rw [integralPath,← hH,hJ'.2,indexU_factor]
  have hAL : H ∣ (indexRow A (B.mul L)).1 ∧ H ∣ (indexRow A (B.mul L)).2 := by
    rw [← hh']
    exact indexRow_vanish_of_output (hr j) (AdjoinRoot.mk_eq_zero.mp (hA j hJ'.1))
  have hE : P*H*Q = indexPrior b i := by
    rw [indexEarlier_split b i k,mul_assoc]
    exact congrArg (P*·) (Finset.mul_prod_erase _ (fun l => indexGate (b l)) hJ)
  have hEval : P*H*Q*Y = A.1*(chooseColumn ((B.mul L).mul T) (pick (b i).1 (b i).2)).1 +
    A.2*(chooseColumn ((B.mul L).mul T) (pick (b i).1 (b i).2)).2 := by
    rw [hE,hY,← hh]
    rfl
  apply indexEqZero_of_locals
  intro S _ _ g
  obtain ⟨l,l',hp⟩ := hPivot S g
  have hZero : (L.mul T).map (g.comp f) = indexZeroBlock := by
    rw [← Block.map_map,show L.mul T = _ from (indexTail_add _ _ _ _).symm,hTail]
    simp [Block.map,indexZeroBlock]
  have hRoot' : (g.comp f) H = 0 := by change g (f H) = 0; rw [hEarlier,map_zero]
  exact indexExceptional_charge (g.comp f) A B L T P H Q (pick (b i).1 (b i).2)
    (indexEarlierLow_row hb hr i k A hA) hAL hCP (monic (b j).1 (b j).2)
    hDouble hRoot' (hQ.map g) hP.ne_zero hZero l l' hp Y hEval

end FibFrame.Gates
