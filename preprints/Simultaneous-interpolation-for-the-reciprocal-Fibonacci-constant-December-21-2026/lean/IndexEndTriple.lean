module

public import IndexEndCharge
public import IndexTailEight

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {p e d n : ℕ}

private theorem indexEndTriple_cubic_unit (h : IndexRootParameters p e d) (w l : ℤ) (s : Bool) (r : ℕ)
    (hr : allowed .sixNeg r) (hR : (r:ℤ)=l*d-3*w) (hl : l=2 ∨ l=3 ∨ l=4)
    (hp : indexTailEightPhase d w s) : IsUnit (indexEval p e d (w,s) (poly .sixNeg r)) := by
  have hd := h.d_pos
  have he := hr.2
  have hw := indexTailEightPhase_even hp
  rcases hl with rfl|rfl|rfl
  · have hs : s=true := by
      unfold indexTailEightPhase at hp
      rcases hp with hh|⟨hD,hh|hh⟩
      · omega
      · omega
      · exact hh.2
    subst s
    exact indexTail_six_unit h w 2 r hr hR (Or.inl rfl) hw
  · apply indexEval_unit_of_parent_power w s hr 2
    rw [indexParentEval h]
    simp only [indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,
      Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [← pow_mul,show (3*2:ℕ)=2*3 by decide,indexPoint_power_even,indexZPower_pow]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 1 _ (by omega) <;> omega
  · have hs : s=false := by
      unfold indexTailEightPhase at hp
      rcases hp with hh|⟨hD,hh|hh⟩
      · omega
      · exact hh.2
      · omega
    subst s
    apply indexEval_unit_of_parent_power w false hr 1
    rw [indexParentEval h]
    simp only [pow_one,indexParentDegree,Mode.slope,split,minus,ite_false,Mode.positive,
      Bool.false_eq_true,Nat.reduceMul,Nat.reduceDiv,add_zero]
    rw [indexPoint_power (j:=3*(w/2)) _ _ _ (by omega)]
    have h₃ : decide (Odd (3:ℕ)) = true := by decide
    simp only [Bool.not_false,h₃,Bool.true_and]
    rw [indexZPower_signed h,ite_eq_left (show true=true from rfl)]
    apply indexZPower_sub_unit h
    apply indexNoRankBetween d 0 _ (by omega) <;> omega

private theorem indexEndTriple_low_band (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hp : indexTailEightPhase d w s) (m : Mode) (r : ℕ)
    (hr : allowed m r) (hs : m.positive = false)
    (hl : 8*(d:ℤ)-400 ≤ indexGateCenter m r w) (hu : indexGateCenter m r w ≤ 18*(d:ℤ)) :
    IsUnit (indexEval p e d (w,s) (poly m r)) ∨ (m,r) = indexPlusNegCell d w := by
  by_cases hRank : (2*(d:ℤ)) ∣ indexGateNumerator m r w
  · obtain ⟨l,hlr⟩ := hRank
    have hc := indexGateCenter_eq m r d w l hlr
    have hL := index_band_integer (show 400 < (d:ℤ) by exact_mod_cast hd) (hc ▸ hl)
      (show _ ≤ 18*(d:ℤ)+400 from by omega)
    cases m <;> try contradiction
    case sixNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      exact Or.inl (indexEndTriple_cubic_unit h w l s r hr
        (by apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide); linear_combination hlr) (by omega) hp)
    case eightNeg =>
      norm_num [indexGateNumerator,Mode.slope,Mode.positive] at hlr hL
      by_cases he : l=6
      · subst l
        right
        refine Prod.ext (show Mode.eightNeg = (indexPlusNegCell d w).1 from rfl) ?_
        change r = (6*(d:ℤ)-4*w).toNat
        omega
      · exact Or.inl (indexTail_eight_unit h w l s r hr
          (by apply mul_left_cancel₀ (a:=(2:ℤ)) (by decide); linear_combination hlr) (by omega))
    case oneNeg => norm_num [Mode.slope] at hL; omega
  · exact Or.inl (indexEval_unit_of_not_rank h _ hr hRank)

theorem indexEndTriple_phase {d : ℕ} {w : ℤ} {s : Bool} (h : indexTailEightPhase d w s) :
    indexEndPhase w s := by
  unfold indexTailEightPhase at h
  rcases h with h|⟨_,h|h⟩
  · exact Or.inl h.2
  · exact Or.inr h
  · exact Or.inl h.1

private theorem indexEndTriple_earlier (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hp : indexTailEightPhase d w s) (hR : 12*w < 24*(d:ℤ))
    {i j : IndexCellNumber n} (hi : indexCells n i = IndexFamily.fifth.negCell d w)
    (hj : j ∈ indexEarlier (indexCells n) i)
    (hLo : 8*(d:ℤ)-400 ≤ indexGateCenter (indexCells n j).1 (indexCells n j).2 w) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) ∨ indexCells n j = indexPlusNegCell d w := by
  by_cases hBand : 15*(d:ℤ)-400 ≤ indexGateCenter (indexCells n j).1 (indexCells n j).2 w
  · exact indexEnd_earlier h hd w s (indexEndTriple_phase hp) hR hi hj hBand
  · have hs := (Finset.mem_filter.mp hj).2.2
    rw [hi,IndexFamily.negCell_sign] at hs
    exact indexEndTriple_low_band h hd w s hp _ _ (indexCells_allowed n j) hs hLo (by omega)

def indexEndTripleTrim (d : ℕ) (w : ℤ) : ℕ := indexTrim (8*(d:ℤ)-12*w)

private theorem indexEndTriple_four_tails (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hLo : 12*w+24 ≤ 8*(d:ℤ)) :
    let B := IndexFamily.fifth.negCell d w
    let H := height B.1 B.2
    let k := indexEndTripleTrim d w
    ∃ a b c t : ℕ, k+a+b+c+t = H ∧
      (indexTail false k a).map (indexEval p e d (w,s)) = indexZeroBlock ∧
      (indexTail false (k+a) b).map (indexEval p e d (w,s)) = indexZeroBlock ∧
      (indexTail false (k+a+b) c).map (indexEval p e d (w,s)) = indexZeroBlock ∧
      (indexTail false (k+a+b+c) t).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let k := indexEndTripleTrim d w
  let m := indexEndTrim d w
  have hk := indexTrim_bounds (8*(d:ℤ)-12*w) (by omega)
  have hm := indexTrim_bounds (15*(d:ℤ)-12*w) (by omega)
  change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hk
  change 48*(m:ℤ) ≤ _ ∧ _ < 48*((m:ℤ)+6) at hm
  have hkm : k ≤ m := by omega
  obtain ⟨b,c,t,hHeight,hb,hc,ht⟩ := indexEnd_three_tails h hd w s hw (by omega)
  have ha : indexEndTripleTrim d w+(m-k)=indexEndTrim d w := Nat.add_sub_of_le hkm
  refine ⟨m-k,b,c,t,by simpa only [ha] using hHeight,?_,?_,?_,?_⟩
  · rw [indexTail_at_reverse h]
    rw [indexTail_first_pair_zero h hd _ s (m-k) (by omega) (by omega)]
    simp [Block.adj,indexZeroBlock]
  · simpa only [ha] using hb
  · simpa only [ha] using hc
  · simpa only [ha] using ht

private theorem indexEndTriple_scale_mul {R : Type*} [CommRing R] (x y : R) (A B : Block R) :
    (A.scale x).mul (B.scale y) = (A.mul B).scale (x*y) := by
  apply Block.ext_parts <;> simp only [Block.scale,Block.mul] <;> ring

private theorem indexEndTriple_scale_four_zero {R : Type*} [CommRing R] (A B C D : Block R)
    (z : R) (hz : z^4 = 0) :
    (((A.scale z).mul (B.scale z)).mul (C.scale z)).mul (D.scale z) = indexZeroBlock := by
  rw [indexEndTriple_scale_mul,indexEndTriple_scale_mul,indexEndTriple_scale_mul]
  have hh : z*z*z*z = 0 := (by ring : z*z*z*z = z^4).trans hz
  rw [hh]
  simp only [Block.scale,zero_mul,indexZeroBlock]

private theorem indexEndTriple_high_tail_zero (x : IndexMoreRing p e d) (j : IndexLabel)
    (hx : indexMoreOne p e d x = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))
    (k a b c t : ℕ)
    (ha : (indexTail false k a).map (indexEval p e d j) = indexZeroBlock)
    (hb : (indexTail false (k+a) b).map (indexEval p e d j) = indexZeroBlock)
    (hc : (indexTail false (k+a+b) c).map (indexEval p e d j) = indexZeroBlock)
    (ht : (indexTail false (k+a+b+c) t).map (indexEval p e d j) = indexZeroBlock) :
    (indexTail false k (a+b+c+t)).map (eval₂RingHom (indexRootReduce p (2*(2*e)) d) x) =
      indexZeroBlock := by
  obtain ⟨A,hA⟩ := indexEnd_scale_of_zero x j hx _ ha
  obtain ⟨B,hB⟩ := indexEnd_scale_of_zero x j hx _ hb
  obtain ⟨C,hC⟩ := indexEnd_scale_of_zero x j hx _ hc
  obtain ⟨D,hD⟩ := indexEnd_scale_of_zero x j hx _ ht
  rw [indexTail_add,indexTail_add,indexTail_add]
  simp only [Nat.add_assoc,Block.map_mul] at hA hB hC hD ⊢
  rw [hA,hB,hC,hD]
  apply indexEndTriple_scale_four_zero
  calc
    ((p:IndexMoreRing p e d)^e)^4 = (p:IndexMoreRing p e d)^(e*4) := (pow_mul _ _ _).symm
    _ = (p:IndexMoreRing p e d)^(2*(2*e)) :=
      congrArg (fun r : ℕ => (p:IndexMoreRing p e d)^r) (by omega)
    _ = 0 := indexMoreRoot_pow_zero p (2*(2*e)) d

theorem indexEnd_oneNeg_triple (h : IndexRootParameters p e d) (he : e=(Nat.fib d).factorization p)
    (hd : 400 < d) (w : ℤ) (s : Bool) (hPhase : indexTailEightPhase d w s)
    (hLo : 12*w+24 ≤ 8*(d:ℤ)) {i : IndexCellNumber n}
    (hi : indexCells n i = IndexFamily.fifth.negCell d w) :
    IndexTripleCharged (indexCells n) i p e d (w,s) := by
  classical
  intro x hx hRx A Y hA hY
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  have hw := indexEndTriple_phase hPhase
  let k := indexEndTripleTrim d w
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
  have hTrim := indexTrim_bounds (8*(d:ℤ)-12*w) (by omega)
  change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hTrim
  have hUnitOr (j : IndexCellNumber n) (hj : j ∈ E) :
      IsUnit (f (indexGate (indexCells n j))) ∨ indexCells n j = indexPlusNegCell d w := by
    obtain ⟨hJ,hH⟩ := Finset.mem_filter.mp hj
    have hjs := (Finset.mem_filter.mp hJ).2.2.trans hsgn
    have hS := (indexSpan_height (indexCells n j)).1
    have hC := indexGateCenter_eq_span (indexCells n j) w
    simp only [hjs,Bool.false_eq_true,ite_false] at hC
    rcases indexEndTriple_earlier h hd w s hPhase (by omega) hi hJ (by omega) with hu|hh
    · exact Or.inl (indexMoreOne_unit _ ((hF _).symm ▸ hu))
    · exact Or.inr hh
  obtain ⟨a,b,c,t,hHeight,ha,hb,hc,ht⟩ := indexEndTriple_four_tails h hd w s (indexEndPhase_even hw) hLo
  change k+a+b+c+t = _ at hHeight
  rw [← hi] at hHeight
  let T := indexTail false k (a+b+c+t)
  have hT : T.map f = indexZeroBlock := indexEndTriple_high_tail_zero x (w,s) hx k a b c t ha hb hc ht
  obtain ⟨⟨v,hv⟩,⟨u,hu⟩⟩ := indexEarlierLow_row (indexCells_inj n)
    (indexCells_allowed n) i k A hA
  have hVU : indexRow A (U (indexCells n i).1.positive k) = (P*v,P*u) := Prod.ext hv hu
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
    have h0 := indexRow_zero_of_map f (v,u) T hT
    rw [show f (indexRow (v,u) T).1 = 0 from congrArg Prod.fst h0,
      show f (indexRow (v,u) T).2 = 0 from congrArg Prod.snd h0,mul_zero,add_zero]
  by_cases hE : ∃ j ∈ E, indexCells n j = indexPlusNegCell d w
  · obtain ⟨j,hj,hjEq⟩ := hE
    have hg : IsUnit (f (∏ l ∈ E.erase j, indexGate (indexCells n l))) := by
      rw [map_prod]
      apply IsUnit.prod_iff.mpr
      intro l hl
      obtain ⟨hne,hl'⟩ := Finset.mem_erase.mp hl
      exact (hUnitOr l hl').resolve_right (fun he' => hne (indexCells_inj n (he'.trans hjEq.symm)))
    have hrm : 8*(indexCells n i).2 = (indexCells n j).2+2*d := by
      rw [hi,hjEq]
      change 8*((2*(d:ℤ)-w)/2).toNat = (6*(d:ℤ)-4*w).toNat+2*d
      have hwe := indexEndPhase_even hw
      omega
    have hmi : (indexCells n i).1 = .oneNeg := by rw [hi]; rfl
    have hmj : (indexCells n j).1 = .eightNeg := by rw [hjEq]; rfl
    have hri : allowed .oneNeg (indexCells n i).2 := hmi ▸ indexCells_allowed n i
    have hrj : allowed .eightNeg (indexCells n j).2 := hmj ▸ indexCells_allowed n j
    have hx' : (poly .oneNeg (indexCells n i).2).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0 := by
      simpa only [indexGate,hmi] using hRx
    obtain ⟨M,hM⟩ := indexEnd_earlier_value h he hri hrj hrm x hx'
    change f (poly .eightNeg (indexCells n j).2) = _ at hM
    have hVal : f (indexGate (indexCells n j)) = (p:IndexMoreRing p e d)^e*M := by simpa only [indexGate,hmj] using hM
    have hProd : (∏ l ∈ E.erase j, indexGate (indexCells n l))*indexGate (indexCells n j) = Q :=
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

end FibFrame.Gates
