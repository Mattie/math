module

public import IndexLateEightFarAlgebra
public import IndexLateEightFinish

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {p e d n : ℕ}

private theorem indexLateEight_clean_no_cubic {d : ℕ} {w : ℤ} {s : Bool}
    (h : indexTailEightPhase d w s) (hU : 12*w+24≤3*(d:ℤ)) :
    ¬ allowed (indexLateEightPossibleCubic d w s).1 (indexLateEightPossibleCubic d w s).2 := by
  unfold indexTailEightPhase at h
  cases s with
  | false =>
    change ¬ allowed .sixNeg (2*(d:ℤ)-3*w).toNat
    intro he
    have h4 : 4 ∣ (2*(d:ℤ)-3*w).toNat := he.2
    have hz : (4:ℤ) ∣ ((2*(d:ℤ)-3*w).toNat:ℤ) := by exact_mod_cast h4
    rw [Int.toNat_of_nonneg (by omega)] at hz
    rcases h with ⟨hd,hw⟩|⟨hd,h|h⟩
    · omega
    · obtain ⟨hw,_⟩ := h
      omega
    · cases h.2
  | true =>
    change ¬ allowed .sixNeg (4*(d:ℤ)-3*w).toNat
    intro he
    have h4 : 4 ∣ (4*(d:ℤ)-3*w).toNat := he.2
    have hz : (4:ℤ) ∣ ((4*(d:ℤ)-3*w).toNat:ℤ) := by exact_mod_cast h4
    rw [Int.toNat_of_nonneg (by omega)] at hz
    rcases h with ⟨hd,hw⟩|⟨hd,h|h⟩
    · omega
    · cases h.2
    · obtain ⟨hw,_⟩ := h
      omega

private theorem indexLateEight_weight_le_one (E : Finset (IndexCellNumber n)) (C : Cell) :
    (∑ j ∈ E, (if indexCells n j=C then 1 else 0 : ℕ)) ≤ 1 := by
  rw [← Finset.card_filter]
  apply Finset.card_le_one.mpr
  intro j hj l hl
  exact indexCells_inj n ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hl).2.symm)

theorem indexLateEight_far_paid (h : IndexRootParameters p e d) (he : e=(Nat.fib d).factorization p)
    (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hLo : w≤-2 ∨ 2≤w)
    (hHi : 12*w+24≤3*(d:ℤ)) (hCap : (w:ℝ)≤2*(Mode.onePos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i=indexPlusNegCell d w)
    (x : IndexMoreRing p e d)
    (hx : indexMoreOne p e d x = (indexRootPoint p e d w s : IndexRootRing p e d))
    (hRx : (indexGate (indexCells n i)).eval₂ (indexRootReduce p (2*(2*e)) d) x=0)
    (A : Packed.O[X] × Packed.O[X]) (Y : Packed.O[X])
    (hA : ∀ j : IndexCellNumber n, j < i → indexOutput (indexCells n) A j=0)
    (hY : indexPrior (indexCells n) i*Y=indexOut (indexCells n i) A)
    (B : ℕ) (hB : 2≤B ∨ B=1 ∧ indexTailEightPhase d w s) :
    ((p:IndexMoreRing p e d)^e)^B * Y.eval₂ (indexRootReduce p (2*(2*e)) d) x = 0 := by
  classical
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  let z : IndexMoreRing p e d := (p:IndexMoreRing p e d)^e
  let k := indexOriginSplit d w
  let l := height (IndexFamily.firstEven.negCell d w).1 (IndexFamily.firstEven.negCell d w).2
  let m := indexTailSixSplit d w
  let H := height (indexCells n i).1 (indexCells n i).2
  let E := indexEarlierHigh (indexCells n) i k
  let L := ∏ j ∈ indexEarlierLow (indexCells n) i k,indexGate (indexCells n j)
  let Q := ∏ j ∈ E,indexGate (indexCells n j)
  let Cubic := indexLateEightPossibleCubic d w s
  let J := IndexFamily.firstEven.negCell d w
  have hs : (indexCells n i).1=.eightNeg := by rw [hi]; rfl
  have hsign : (indexCells n i).1.positive=false := by rw [hs]; rfl
  have hG : indexGate (indexCells n i)=poly .eightNeg (indexCells n i).2 := by simp [indexGate,hs]
  have hr : allowed .eightNeg (indexCells n i).2 := hs ▸ indexCells_allowed n i
  have hp16 : 16<p := indexRoot_large_prime h 16 (by omega)
  obtain ⟨hkl,hlm,hmH,hT₁,hT₂,hT₃⟩ := indexLateEight_far_tails h hd w s hw hHi
  change k≤l at hkl
  change l≤m at hlm
  change m≤_ at hmH
  rw [← hi] at hmH hT₃
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := indexEarlierLow_row (indexCells_inj n) (indexCells_allowed n) i k A hA
  let V := (u,v)
  have hV : indexRow A (U false k)=(L*V.1,L*V.2) := by
    rw [← hsign]
    exact Prod.ext hu hv
  have hV0 := indexOrigin_prefix_row h P hp hd w s hw hLo hHi hCap hsign A hA V hV
  have hSize : l-k+(m-l)+(H-m)=H-k := by omega
  have hka : k+(l-k)=l := Nat.add_sub_of_le hkl
  have hkb : k+(l-k)+(m-l)=m := by omega
  have hTail : Prod.map f f (indexRow V (indexTail false k (H-k)))=(0,0) := by
    rw [← hSize]
    exact indexLateEight_far_high_zero x (w,s) hx V k (l-k) (m-l) (H-m) hV0 hT₁
      (by simpa only [hka] using hT₂) (by simpa only [hkb] using hT₃)
  have hkH : k≤H := by omega
  have hQuot := indexLateEight_polynomial_quotient k (H-k) (Nat.add_sub_of_le hkH) hsign
    A V L Q Y (monic_prod_of_monic _ _ (fun j _ => monic (indexCells n j).1 (indexCells n j).2)).ne_zero
    (indexEarlier_split (indexCells n) i k).symm hY hV
  have hz : f Q*f Y=0 := by
    rw [← map_mul,hQuot,map_add,map_mul]
    have ha : f (indexRow V (indexTail false k (H-k))).1=0 := congrArg Prod.fst hTail
    have hb : f (indexRow V (indexTail false k (H-k))).2=0 := congrArg Prod.snd hTail
    rw [ha,hb,mul_zero,add_zero]
  let a := fun j : IndexCellNumber n => if indexCells n j=Cubic then 1 else if indexCells n j=J then 1 else 0
  have hWeight : (∑ j ∈ E,a j)≤B := by
    have hJ := indexLateEight_weight_le_one E J
    have hC := indexLateEight_weight_le_one E Cubic
    rcases hB with h|⟨rfl,hclean⟩
    · have hh : (∑ j ∈ E,a j) ≤
          (∑ j ∈ E, (if indexCells n j=Cubic then 1 else 0 : ℕ))+
          (∑ j ∈ E, (if indexCells n j=J then 1 else 0 : ℕ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j hj
        by_cases he : indexCells n j=Cubic <;> simp [a,he]
      exact (hh.trans (add_le_add hC hJ)).trans (show 1+1≤B from h)
    · apply le_trans _ hJ
      apply Finset.sum_le_sum
      intro j hj
      have hn : indexCells n j≠Cubic := by
        intro he
        have hAllowed := indexCells_allowed n j
        rw [he] at hAllowed
        exact indexLateEight_clean_no_cubic hclean hHi hAllowed
      simp [a,hn]
  have hEach (j : IndexCellNumber n) (hj : j∈E) :
      ∃ c U : IndexMoreRing p e d, IsUnit U ∧ f (indexGate (indexCells n j))*c=z^(a j)*U := by
    by_cases hC : indexCells n j=Cubic
    · have hjM : (indexCells n j).1=.sixNeg := by
        rw [hC]
        cases s <;> rfl
      have hrJ : allowed .sixNeg (indexCells n j).2 := hjM ▸ indexCells_allowed n j
      let q := if s then 2 else 10
      have hq : 0<q ∧ q<p := by cases s <;> dsimp [q] <;> omega
      have hExp : (indexCells n i).2*3=4*(indexCells n j).2+d*q := by
        rw [hi,hC]
        cases s <;> dsimp [q,Cubic,indexLateEightPossibleCubic,indexLateEightEarlyCubic,indexLateEightCubic,
          indexPlusNegCell,indexPlusNegRem] <;> omega
      obtain ⟨c,U,hU,hc⟩ := indexLateEight_cubic_value h he x hr hrJ hq.1 hq.2 hExp (hG ▸ hRx)
      refine ⟨c,U,hU,?_⟩
      have ha : a j=1 := ite_eq_left hC
      rw [ha,pow_one]
      simp only [indexGate,hjM]
      change f (poly .sixNeg (indexCells n j).2)*c=z*U
      exact hc
    · by_cases hJ : indexCells n j=J
      · have hjM : (indexCells n j).1=.eightNeg := by rw [hJ]; rfl
        have hrJ : allowed .eightNeg (indexCells n j).2 := hjM ▸ indexCells_allowed n j
        have hExp : (indexCells n i).2*1=(indexCells n j).2+d*4 := by
          rw [hi,hJ]
          change (6*(d:ℤ)-4*w).toNat*1=(2*(d:ℤ)-4*w).toNat+d*4
          omega
        obtain ⟨u,hu⟩ := indexLateEight_value h he hr (by decide) (by omega) hExp x (hG ▸ hRx)
        obtain ⟨c,hc⟩ := map_dvd f (indexLateEight_parent_eight hrJ)
        have hc' : f (X^16-C (Packed.q^(indexCells n j).2))=f (poly .eightNeg (indexCells n j).2)*c := hc
        refine ⟨c,u,u.isUnit,?_⟩
        have ha : a j=1 := by simp [a,hJ]
        rw [ha,pow_one]
        simp only [indexGate,hjM]
        change f (poly .eightNeg (indexCells n j).2)*c=z*u
        rw [← hc']
        simp only [Nat.mul_one] at hu
        change f (X^16-C (Packed.q^(indexCells n j).2))=z*u at hu
        exact hu
      · have hClass := indexLateEight_far_earlier h hd w s hw hHi hi hj
        have hUnit := hClass.resolve_right (fun h => h.elim hC hJ)
        refine ⟨1,f (indexGate (indexCells n j)),indexMoreOne_unit _ ?_,?_⟩
        · exact (indexLateEight_eval_reduce x (w,s) hx _).symm ▸ hUnit
        · simp [a,hC,hJ]
  have hc := indexLateEight_cancel_product E (fun j => f (indexGate (indexCells n j)))
    z (f Y) a 0 B hEach hWeight (by simpa only [Q,map_prod,pow_zero,one_mul] using hz)
  change z^B*f Y=0
  simpa only [zero_add] using hc

theorem indexLateEight_far_double (h : IndexRootParameters p e d) (he : e=(Nat.fib d).factorization p)
    (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hLo : w≤-2 ∨ 2≤w)
    (hHi : 12*w+24≤3*(d:ℤ)) (hCap : (w:ℝ)≤2*(Mode.onePos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i=indexPlusNegCell d w) :
    IndexEndDoubleCharged (indexCells n) i p e d (w,s) := by
  intro x hx hRx A Y hA hY
  have hc := indexLateEight_far_paid h he P hp hd w s hw hLo hHi hCap hi x hx hRx A Y hA hY 2 (Or.inl le_rfl)
  apply indexMore_cancel_scalar p (2*(2*e)) (2*e) (2*e) d (by omega) h.prime_nat.ne_zero
  have hpow : (p:IndexMoreRing p e d)^(2*e) = ((p:IndexMoreRing p e d)^e)^2 :=
    (congrArg (fun j : ℕ => (p:IndexMoreRing p e d)^j) (Nat.mul_comm 2 e)).trans
      (pow_mul (p:IndexMoreRing p e d) e 2)
  rw [hpow]
  exact hc

theorem indexLateEight_far_triple (h : IndexRootParameters p e d) (he : e=(Nat.fib d).factorization p)
    (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hPhase : indexTailEightPhase d w s) (hLo : w≤-2 ∨ 2≤w)
    (hHi : 12*w+24≤3*(d:ℤ)) (hCap : (w:ℝ)≤2*(Mode.onePos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i=indexPlusNegCell d w) :
    IndexTripleCharged (indexCells n) i p e d (w,s) := by
  intro x hx hRx A Y hA hY
  have hc := indexLateEight_far_paid h he P hp hd w s (indexTailEightPhase_even hPhase)
    hLo hHi hCap hi x hx hRx A Y hA hY 1 (Or.inr ⟨rfl,hPhase⟩)
  apply indexMore_cancel_scalar p (2*(2*e)) e (3*e) d (by omega) h.prime_nat.ne_zero
  simpa only [pow_one] using hc

end FibFrame.Gates
