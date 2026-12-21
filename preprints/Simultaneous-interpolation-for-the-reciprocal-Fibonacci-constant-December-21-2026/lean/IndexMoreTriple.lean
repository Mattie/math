module

public import IndexMoreValuation
public import IndexMoreBand

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {N p e d n : ℕ}

/-- The divided output vanishes at precision 3e whenever the simple root
has been lifted to precision 4e. -/
def IndexTripleCharged (b : Fin N → Cell) (i : Fin N) (p e d : ℕ) (a : IndexLabel) : Prop :=
  ∀ x : IndexMoreRing p e d,
    indexMoreOne p e d x = (indexRootPoint p e d a.1 a.2 : IndexRootRing p e d) →
    (indexGate (b i)).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0 →
    ∀ (A : Packed.O[X] × Packed.O[X]) (Y : Packed.O[X]),
      (∀ j : Fin N, j < i → indexOutput b A j = 0) →
      indexPrior b i * Y = indexOut (b i) A →
      indexMoreThree p e d (Y.eval₂ (indexRootReduce p (2*(2*e)) d) x) = 0

private theorem indexMore_scale_mul {R : Type*} [CommRing R] (x y : R) (A B : Block R) :
    (A.scale x).mul (B.scale y) = (A.mul B).scale (x*y) := by
  apply Block.ext_parts <;> simp only [Block.scale,Block.mul] <;> ring

private theorem indexMore_scale_four_zero {R : Type*} [CommRing R] (A B C D : Block R)
    (z : R) (hz : z^4 = 0) :
    (((A.scale z).mul (B.scale z)).mul (C.scale z)).mul (D.scale z) = indexZeroBlock := by
  rw [indexMore_scale_mul,indexMore_scale_mul,indexMore_scale_mul]
  have hh : z*z*z*z = 0 := (by ring : z*z*z*z = z^4).trans hz
  rw [hh]
  simp only [Block.scale,zero_mul,indexZeroBlock]

private theorem indexMore_scale_of_zero (x : IndexMoreRing p e d) (j : IndexLabel)
    (hx : indexMoreOne p e d x = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))
    (M : Block Packed.O[X]) (hM : M.map (indexEval p e d j) = indexZeroBlock) :
    ∃ B : Block (IndexMoreRing p e d), M.map (eval₂RingHom (indexRootReduce p (2*(2*e)) d) x) =
      B.scale ((p:IndexMoreRing p e d)^e) := by
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  have hh (P : Packed.O[X]) : indexMoreOne p e d (f P) = indexEval p e d j P := by
    unfold indexMoreOne
    change indexMoreReduce p (2*(2*e)) e d _ (P.eval₂ (indexRootReduce p (2*(2*e)) d) x) = _
    unfold indexMoreOne at hx
    rw [indexMoreReduce_eval,hx]
    rfl
  let A := M.map f
  have hD (z : IndexMoreRing p e d) (hz : indexMoreOne p e d z = 0) :
      (p:IndexMoreRing p e d)^e ∣ z := indexMoreReduce_kernel_dvd _ _ _ _ _ hz
  have ha := hD A.a (by
    change indexMoreOne p e d (f M.a) = 0
    rw [hh]
    exact congrArg Block.a hM)
  have hb := hD A.b (by
    change indexMoreOne p e d (f M.b) = 0
    rw [hh]
    exact congrArg Block.b hM)
  have hc := hD A.c (by
    change indexMoreOne p e d (f M.c) = 0
    rw [hh]
    exact congrArg Block.c hM)
  have hd := hD A.d (by
    change indexMoreOne p e d (f M.d) = 0
    rw [hh]
    exact congrArg Block.d hM)
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  exact ⟨⟨a,b,c,d⟩,Block.ext_parts ha hb hc hd⟩

private theorem indexMore_high_tail_zero (x : IndexMoreRing p e d) (j : IndexLabel)
    (hx : indexMoreOne p e d x = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))
    (k a b c t : ℕ)
    (ha : (indexTail false k a).map (indexEval p e d j) = indexZeroBlock)
    (hb : (indexTail false (k+a) b).map (indexEval p e d j) = indexZeroBlock)
    (hc : (indexTail false (k+a+b) c).map (indexEval p e d j) = indexZeroBlock)
    (ht : (indexTail false (k+a+b+c) t).map (indexEval p e d j) = indexZeroBlock) :
    (indexTail false k (a+b+c+t)).map (eval₂RingHom (indexRootReduce p (2*(2*e)) d) x) =
      indexZeroBlock := by
  obtain ⟨A,hA⟩ := indexMore_scale_of_zero x j hx _ ha
  obtain ⟨B,hB⟩ := indexMore_scale_of_zero x j hx _ hb
  obtain ⟨C,hC⟩ := indexMore_scale_of_zero x j hx _ hc
  obtain ⟨D,hD⟩ := indexMore_scale_of_zero x j hx _ ht
  rw [indexTail_add,indexTail_add,indexTail_add]
  simp only [Nat.add_assoc,Block.map_mul] at hA hB hC hD ⊢
  rw [hA,hB,hC,hD]
  apply indexMore_scale_four_zero
  calc
    ((p:IndexMoreRing p e d)^e)^4 = (p:IndexMoreRing p e d)^(e*4) := (pow_mul _ _ _).symm
    _ = (p:IndexMoreRing p e d)^(2*(2*e)) :=
      congrArg (fun r : ℕ => (p:IndexMoreRing p e d)^r) (by omega)
    _ = 0 := indexMoreRoot_pow_zero p (2*(2*e)) d

private theorem indexMore_neg_mode (rev : Bool) (d : ℕ) (w : ℤ) :
    ((indexHalfFamily rev).negCell d w).1 = .eightNeg := by cases rev <;> rfl

private theorem indexMore_rem_eq (rev : Bool) (d : ℕ) (w : ℤ)
    (hLo : 12*w+24 ≤ indexMoreStart rev*d) (hd : 400 < d) :
    ((indexHalfFamily rev).negCell d w).2 = (indexMoreEarlierCell rev d w).2+4*d := by
  cases rev <;> norm_num [indexHalfFamily,IndexFamily.negCell,IndexFamily.negRem,indexMoreEarlierCell,
    indexMoreIntermediate,indexMoreStart] at hLo ⊢ <;> omega

theorem indexMore_triple (rev : Bool) (h : IndexRootParameters p e d) (he : e=(Nat.fib d).factorization p)
    (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=1) (hLo : 12*w+24 ≤ indexMoreStart rev*d)
    {i : IndexCellNumber n} (hi : indexCells n i = (indexHalfFamily rev).negCell d w) :
    IndexTripleCharged (indexCells n) i p e d (w,s) := by
  classical
  intro x hx hRx A Y hA hY
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  let k := indexMoreTrim rev d w
  let E := indexEarlierHigh (indexCells n) i k
  let P := ∏ j ∈ indexEarlierLow (indexCells n) i k, indexGate (indexCells n j)
  let Q := ∏ j ∈ E, indexGate (indexCells n j)
  have hF (B : Packed.O[X]) : indexMoreOne p e d (f B) = indexEval p e d (w,s) B := by
    unfold indexMoreOne
    change indexMoreReduce p (2*(2*e)) e d _ (B.eval₂ (indexRootReduce p (2*(2*e)) d) x) = _
    unfold indexMoreOne at hx
    rw [indexMoreReduce_eval,hx]
    rfl
  have hsgn : (indexCells n i).1.positive = false := by rw [hi,IndexFamily.negCell_sign]
  have hR : 12*w < (indexHalfFamily rev).right*d := by
    cases rev <;> simp [indexMoreStart,indexHalfFamily,IndexFamily.right] at hLo ⊢ <;> omega
  have hTrim := indexTrim_bounds (indexMoreStart rev*d-12*w) (by omega)
  have hUnitOr (j : IndexCellNumber n) (hj : j ∈ E) :
      IsUnit (f (indexGate (indexCells n j))) ∨ indexCells n j = indexMoreEarlierCell rev d w := by
    obtain ⟨hJ,hH⟩ := Finset.mem_filter.mp hj
    have hjs := (Finset.mem_filter.mp hJ).2.2.trans hsgn
    have hS := (indexSpan_height (indexCells n j)).1
    have hC := indexGateCenter_eq_span (indexCells n j) w
    simp only [hjs,Bool.false_eq_true,ite_false] at hC
    have hh : indexMoreStart rev*d-12*w < 48*((k:ℤ)+6) := hTrim.2
    rcases indexMore_earlier rev h hd w s hw hR hi hJ (by omega) with hu|he
    · apply Or.inl
      exact indexMoreOne_unit _ ((hF _).symm ▸ hu)
    · exact Or.inr he
  obtain ⟨a,b,c,t,hHeight,ha,hb,hc,ht⟩ := indexMore_four_tails rev h hd w s hw hLo
  change k+a+b+c+t = _ at hHeight
  rw [← hi] at hHeight
  have hTail := indexMore_high_tail_zero x (w,s) hx k a b c t ha hb hc ht
  obtain ⟨⟨v,hv⟩,⟨u,hu⟩⟩ := indexEarlierLow_row (indexCells_inj n)
    (indexCells_allowed n) i k A hA
  have hVU : indexRow A (U (indexCells n i).1.positive k) = (P*v,P*u) := Prod.ext hv hu
  let T := indexTail false k (a+b+c+t)
  have hPQ : P*Q = indexPrior (indexCells n) i := (indexEarlier_split (indexCells n) i k).symm
  have hP : P ≠ 0 :=
    (monic_prod_of_monic _ _ (fun j _ => monic (indexCells n j).1 (indexCells n j).2)).ne_zero
  have hq : Q*Y = (indexRow (v,u) T).1+(pick (indexCells n i).1 (indexCells n i).2:Packed.O[X])*(indexRow (v,u) T).2 := by
    apply mul_left_cancel₀ hP
    rw [← mul_assoc,hPQ,hY]
    unfold indexOut integralColumn
    rw [indexRow_choice,integralPath,← hHeight,show k+a+b+c+t=k+(a+b+c+t) by omega,
      indexU_factor,indexRow_mul,hVU,hsgn]
    simp only [T,indexRow]
    ring
  have hz : f Q * f Y = 0 := by
    rw [← map_mul,hq,map_add,map_mul]
    have h0 := indexRow_zero_of_map f (v,u) T hTail
    rw [show f (indexRow (v,u) T).1 = 0 from congrArg Prod.fst h0,
      show f (indexRow (v,u) T).2 = 0 from congrArg Prod.snd h0,mul_zero,add_zero]
  by_cases hE : ∃ j ∈ E, indexCells n j = indexMoreEarlierCell rev d w
  · obtain ⟨j,hj,hjEq⟩ := hE
    have hg : IsUnit (f (∏ l ∈ E.erase j, indexGate (indexCells n l))) := by
      rw [map_prod]
      apply IsUnit.prod_iff.mpr
      intro l hl
      obtain ⟨hne,hl'⟩ := Finset.mem_erase.mp hl
      exact (hUnitOr l hl').resolve_right (fun he' => hne (indexCells_inj n (he'.trans hjEq.symm)))
    have hrm : (indexCells n i).2 = (indexCells n j).2+4*d := by
      rw [hi,hjEq]
      exact indexMore_rem_eq rev d w hLo hd
    have hmi : (indexCells n i).1 = .eightNeg := by rw [hi,indexMore_neg_mode]
    have hmj : (indexCells n j).1 = .eightNeg := by rw [hjEq]; rfl
    have hri : allowed .eightNeg (indexCells n i).2 := hmi ▸ indexCells_allowed n i
    have hrj : allowed .eightNeg (indexCells n j).2 := hmj ▸ indexCells_allowed n j
    have hx' : (poly .eightNeg (indexCells n i).2).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0 := by
      simpa only [indexGate,hmi] using hRx
    obtain ⟨M,hM⟩ := indexMore_earlier_value h he hri hrj hrm x hx'
    change f (poly .eightNeg (indexCells n j).2) = _ at hM
    have hVal : f (indexGate (indexCells n j)) = (p:IndexMoreRing p e d)^e*M := by
      simpa only [indexGate,hmj] using hM
    have hProd : (∏ l ∈ E.erase j,indexGate (indexCells n l))*indexGate (indexCells n j) = Q :=
      Finset.prod_erase_mul _ _ hj
    rw [← hProd,map_mul,hVal] at hz
    have he' : (p:IndexMoreRing p e d)^e*f Y = 0 := by
      apply M.isUnit.mul_left_inj.mp
      rw [zero_mul]
      apply hg.mul_left_inj.mp
      rw [zero_mul]
      linear_combination hz
    exact indexMore_cancel_scalar p _ e (3*e) d (by omega) h.prime_nat.ne_zero (f Y) he'
  · have hQ : IsUnit (f Q) := by
      rw [show Q = _ from rfl,map_prod]
      exact IsUnit.prod_iff.mpr (fun j hj => (hUnitOr j hj).resolve_right (fun he' => hE ⟨j,hj,he'⟩))
    change indexMoreThree p e d (f Y) = 0
    rw [hQ.mul_right_eq_zero.mp hz,map_zero]

theorem indexMore_third_triple (h : IndexRootParameters p e d) (he : e=(Nat.fib d).factorization p)
    (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=1) (hLo : 12*w+24 ≤ -4*(d:ℤ))
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.third.negCell d w) :
    IndexTripleCharged (indexCells n) i p e d (w,s) :=
  indexMore_triple false h he hd w s hw hLo hi

theorem indexMore_first_triple (h : IndexRootParameters p e d) (he : e=(Nat.fib d).factorization p)
    (hd : 400 < d) (w : ℤ) (s : Bool) (hw : w%2=1) (hLo : 12*w+24 ≤ -16*(d:ℤ))
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.firstOdd.negCell d w) :
    IndexTripleCharged (indexCells n) i p e d (w,s) :=
  indexMore_triple true h he hd w s hw hLo hi

end FibFrame.Gates
