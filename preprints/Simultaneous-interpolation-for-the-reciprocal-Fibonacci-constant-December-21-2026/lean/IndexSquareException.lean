module

public import IndexSquareStep

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates
open Packed FibonacciSpacing

variable {N : ℕ}

theorem indexTwice_exception {p e d : ℕ} {b : Fin N → Cell}
    (hb : Function.Injective b) (hr : ∀ i, allowed (b i).1 (b i).2)
    (i j : Fin N) (s : IndexLabel) (k a c t : ℕ)
    (hJ : j ∈ indexEarlierHigh b i k)
    (hI : k+(a+c)+t = height (b i).1 (b i).2)
    (hH : k+a = height (b j).1 (b j).2)
    (hLast : (indexTail (b i).1.positive (k+(a+c)) t).map (indexEval p e d s) = indexZeroBlock)
    (hEarlier : indexEval p e d s (indexGate (b j)) = 0)
    (hTail : (indexTail (b i).1.positive k (a+c)).map (indexEval p e d s) = indexZeroBlock)
    (hDouble : (indexGate (b j))^2 ∣ (indexTail (b i).1.positive k a).det)
    (hUnit : ∀ l ∈ (indexEarlierHigh b i k).erase j,
      IsUnit (indexEval p e d s (indexGate (b l))))
    (hPivot : ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
      ∃ k' l : Fin 2, IsUnit (((indexTail (b i).1.positive k a).map
        (g.comp (indexEval p e d s))).mat k' l)) :
    IndexTwice b i p e d s := by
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
  have hE : P*H*Q = indexPrior b i := by
    rw [indexEarlier_split b i k,mul_assoc]
    exact congrArg (P*·) (Finset.mul_prod_erase _ (fun l => indexGate (b l)) hJ)
  refine indexTwice_of_split i s (k+(a+c)) t hI (P*H) Q
    (mul_ne_zero hP.ne_zero (monic (b j).1 (b j).2).ne_zero) hQ hE ?_ hLast
  intro A hA
  have hh : U (b i).1.positive (k+(a+c)) = (B.mul L).mul T := by
    rw [indexU_factor,indexTail_add,← Block.mul_assoc]
  have hh' : integralPath (b j).1 (b j).2 = B.mul L := by
    rw [integralPath,← hH,hJ'.2,indexU_factor]
  have hAL : H ∣ (indexRow A (B.mul L)).1 ∧ H ∣ (indexRow A (B.mul L)).2 := by
    rw [← hh']
    exact indexRow_vanish_of_output (hr j) (AdjoinRoot.mk_eq_zero.mp (hA j hJ'.1))
  have hrow := indexEarlierLow_row hb hr i (k+(a+c)) A hA
  have hdiv : P*H ∣ ∏ l ∈ indexEarlierLow b i (k+(a+c)), indexGate (b l) := by
    have hm : j ∉ indexEarlierLow b i k := fun hj =>
      (Finset.mem_filter.mp hJ).2.not_ge (Finset.mem_filter.mp hj).2
    have hh' : insert j (indexEarlierLow b i k) ⊆ indexEarlierLow b i (k+(a+c)) := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl|hl
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hJ).1, by omega⟩
      · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_filter.mpr ⟨h₁,by omega⟩
    simpa only [Finset.prod_insert hm, P, H, mul_comm] using
      Finset.prod_dvd_prod_of_subset _ _ (fun l => indexGate (b l)) hh'
  obtain ⟨V₁,h₁⟩ := hdiv.trans hrow.1
  obtain ⟨V₂,h₂⟩ := hdiv.trans hrow.2
  let V := (V₁,V₂)
  have hV : indexRow A (U (b i).1.positive (k+(a+c))) = (P*H*V.1,P*H*V.2) := Prod.ext h₁ h₂
  refine ⟨V,hV,?_⟩
  have hZ (m : ℕ) : f (V.1+(m:O[X])*V.2) = 0 := by
    apply indexEqZero_of_locals
    intro S _ _ g
    obtain ⟨l,l',hp⟩ := hPivot S g
    have hZero : (L.mul T).map (g.comp f) = indexZeroBlock := by
      rw [← Block.map_map,show L.mul T = _ from (indexTail_add _ _ _ _).symm,hTail]
      simp [Block.map,indexZeroBlock]
    have hRoot' : (g.comp f) H = 0 := by change g (f H) = 0; rw [hEarlier,map_zero]
    refine indexExceptional_charge (g.comp f) A B L T P H 1 m
      (indexEarlierLow_row hb hr i k A hA) hAL hCP (monic (b j).1 (b j).2)
      hDouble hRoot' (by simp) hP.ne_zero hZero l l' hp (V.1+(m:O[X])*V.2) ?_
    rw [indexRow_choice,← hh,hV]
    ring
  have hv : f V.1 = 0 := by simpa using hZ 0
  have hv' : f V.2 = 0 := by simpa [hv] using hZ 1
  exact Prod.ext hv hv'

end FibFrame.Gates
