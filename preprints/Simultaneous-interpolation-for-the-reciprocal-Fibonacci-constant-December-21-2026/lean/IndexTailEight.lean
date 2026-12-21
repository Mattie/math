module

public import IndexTailCharge

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

/-- The integer phases in which neither reverse cubic is present. -/
def indexTailEightPhase (d : ℕ) (w : ℤ) (s : Bool) : Prop :=
  (d%2=0 ∧ w%4=2) ∨ (d%2=1 ∧ ((w%4=0 ∧ s=false) ∨ (w%4=2 ∧ s=true)))

theorem indexTailEightPhase_even {d : ℕ} {w : ℤ} {s : Bool} (h : indexTailEightPhase d w s) : w%2=0 := by
  unfold indexTailEightPhase at h
  omega

private theorem indexTailEight_pos_sign {d : ℕ} {w : ℤ} {s : Bool} (h : indexTailEightPhase d w s)
    {r : ℕ} (hR : (r:ℤ)=3*w-2*d) (hr : 4 ∣ r) : s=true := by
  unfold indexTailEightPhase at h
  rcases h with h|⟨hd,h|h⟩
  · omega
  · omega
  · exact h.2

private theorem indexTailEight_cubic_unit (h : IndexRootParameters p e d) (w l : ℤ) (s : Bool) (r : ℕ)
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

private theorem indexTailEight_band (h : IndexRootParameters p e d) (hd : 400 < d)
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
      exact Or.inl (indexTailEight_cubic_unit h w l s r hr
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

private theorem indexTailEight_earlier (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hp : indexTailEightPhase d w s) (hR : 12*w < 18*(d:ℤ))
    {i j : IndexCellNumber n} (hi : indexCells n i = indexPlusNegCell d w)
    (hj : j ∈ indexEarlier (indexCells n) i)
    (hLo : 8*(d:ℤ)-400 ≤ indexGateCenter (indexCells n j).1 (indexCells n j).2 w) :
    IsUnit (indexEval p e d (w,s) (indexGate (indexCells n j))) := by
  have hjs := (Finset.mem_filter.mp hj).2.1
  have hsign := (Finset.mem_filter.mp hj).2.2
  have hS : (indexPlusNegCell d w).1.positive = false := rfl
  rw [hi,hS] at hsign
  have hv := indexSpan_earlier n hj
  rw [hi,indexPlusNegCell_span d w hR] at hv
  have hc := indexGateCenter_eq_span (indexCells n j) w
  simp only [hsign,Bool.false_eq_true,ite_false] at hc
  rcases indexTailEight_band h hd w s hp _ _ (indexCells_allowed n j) hsign hLo (by omega) with hU|he
  · exact hU
  · exact (hjs.ne (indexCells_inj n (he.trans hi.symm))).elim

private theorem indexTailEight_fourth_contains (d H : ℕ) (w : ℤ) (hd : 100 ≤ d)
    (hl : 12*w+24 ≤ 15*(d:ℤ)) (hr : 16*(d:ℤ)+24 ≤ 12*(w+4*(H:ℤ))) :
    ∃ k r : ℕ, k+r ≤ H ∧ IndexPairWitness d (w+4*(k:ℤ)) r := by
  let K := (5*(d:ℤ)-4*w-2)/16
  have hK : 0 ≤ K := by dsimp [K]; omega
  let k := K.toNat
  have hk : (k:ℤ)=K := Int.toNat_of_nonneg hK
  let W := w+4*(k:ℤ)
  have hj : 2 ≤ 5*(d:ℤ)-4*W ∧ 5*(d:ℤ)-4*W ≤ 17 := by dsimp [W,K] at *; omega
  have hi : 1 ≤ 4*(d:ℤ)-3*W := by omega
  let i := (4*(d:ℤ)-3*W).toNat
  let j := (5*(d:ℤ)-4*W).toNat
  have hia : (i:ℤ)=4*d-3*W := Int.toNat_of_nonneg (by omega)
  have hja : (j:ℤ)=5*d-4*W := Int.toNat_of_nonneg (by omega)
  let r := (i+11)/12
  have hlen : k+r ≤ H := by dsimp [W,r] at *; omega
  refine ⟨k,r,hlen,.fourth i j ⟨by omega,?_,?_⟩ ⟨by omega,by omega,?_⟩ hia hja⟩ <;>
    dsimp [r] at * <;> omega

private theorem indexTailEight_split_last (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hHi : 12*w+24 ≤ 9*(d:ℤ)) :
    let m := indexTailSixSplit d w
    let H := height (indexPlusNegCell d w).1 (indexPlusNegCell d w).2
    9*(d:ℤ)+24 ≤ 12*(w+4*(m:ℤ)) ∧ m ≤ H ∧
      (indexTail false m (H-m)).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let H := height (indexPlusNegCell d w).1 (indexPlusNegCell d w).2
  let m := indexTailSixSplit d w
  have hR : 12*w < 18*(d:ℤ) := by omega
  have hS := indexSpan_height (indexPlusNegCell d w)
  rw [indexPlusNegCell_span d w hR] at hS
  change 48*((H:ℤ)-2) ≤ 18*(d:ℤ)-12*w ∧ 18*(d:ℤ)-12*w < 48*((H:ℤ)-1) at hS
  have hm' : (m:ℤ)=(12*(d:ℤ)-12*w+47)/48 := by dsimp [m,indexTailSixSplit]; omega
  have hm : m ≤ H := by omega
  refine ⟨by omega,hm,?_⟩
  let W := w+4*(m:ℤ)
  obtain ⟨k,r,hkr,hPair⟩ := indexTailEight_fourth_contains d (H-m) W (by omega)
    (by dsimp [W]; omega) (by dsimp [W]; omega)
  exact indexTail_root_zero h (by omega) (w,s) false m (H-m) k r hkr hPair

theorem indexTail_eightNeg_twice (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool) (hPhase : indexTailEightPhase d w s)
    (hHi : 12*w+24 ≤ 9*(d:ℤ))
    (hGuard : 12*w+24 ≤ 8*(d:ℤ) ∨ 8*(d:ℤ)+24 ≤ 12*w)
    (hCap : (w:ℝ) ≤ (8:ℝ)*d/12+2*(Mode.sixOther.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i = indexPlusNegCell d w) :
    IndexDoubleCharged (indexCells n) i p e d (w,s) := by
  obtain ⟨hBreak,hm,hTail⟩ := indexTailEight_split_last h hd w s hHi
  refine indexTail_twice h P hp hd w s (indexTailEightPhase_even hPhase) hHi hGuard hCap ?_
    (by rw [hi]; rfl) (fun _ hj hLo => indexTailEight_earlier h hd w s hPhase (by omega) hi hj hLo)
    hBreak (by simpa [hi] using hm) (by simpa [hi] using hTail)
  intro hLo hr
  exact indexTailEight_pos_sign hPhase (indexTailPos_remainder d w hLo) hr


end FibFrame.Gates
