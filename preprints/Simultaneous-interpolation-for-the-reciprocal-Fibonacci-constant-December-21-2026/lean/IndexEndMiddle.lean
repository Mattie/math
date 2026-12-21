module

public import IndexEndCharge
public import IndexPlusMiddleCharge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open Polynomial FibonacciMass
open scoped BigOperators
namespace FibFrame.Gates

variable {p e d n : ℕ}

private theorem indexEndMiddle_row (h : IndexRootParameters p e d) (P : IndexPivotData)
    (hp : ¬ p ∣ P.c.natAbs) (hd : 400 < d) (w : ℤ) (s : Bool)
    (hLo : 15*(d:ℤ)+24 ≤ 12*w) (hHi : 12*w+24 ≤ 16*(d:ℤ))
    (hCap : (w:ℝ) ≤ IndexFamily.fourth.windowHi n d) {i : IndexCellNumber n}
    (hi : indexCells n i = IndexFamily.fifth.negCell d w)
    (A : Packed.O[X] × Packed.O[X]) (hA : ∀ j : IndexCellNumber n, j < i → indexOutput (indexCells n) A j = 0) :
    let m := indexMoreSplit (17*(d:ℤ)) w
    Prod.map (indexEval p e d (w,s)) (indexEval p e d (w,s)) (indexRow A (U false m)) = (0,0) := by
  let m := indexMoreSplit (17*(d:ℤ)) w
  let B := IndexFamily.fourth.posCell d w
  let K := height B.1 B.2
  let f := indexEval p e d (w,s)
  let M := indexGateProduct (indexRootReduce p e d) (indexRootPoint p e d w s) m
  have hroom := (indexEnd_split_bounds (17*(d:ℤ)) w (by omega)).1
  have hBm := indexPos_mem_cells .fourth n d w (by change 15*(d:ℤ)<12*w; omega) hCap
  let j := (indexOrder n).symm ⟨_,hBm⟩
  have hj : indexCells n j = B := congrArg Subtype.val ((indexOrder n).apply_symm_apply _)
  have hNeg : (indexCells n i).1.positive = false := by rw [hi,IndexFamily.negCell_sign]
  have hPos : (indexCells n j).1.positive = true := by rw [hj]; rfl
  have hji := indexCells_positive_first n hPos hNeg
  have hRoot : f (indexGate B) = 0 := by
    have hl : IndexFamily.fourth.left*d < 12*w := by change 15*(d:ℤ)<12*w; omega
    exact indexCharge_eightPos h w s _ (IndexFamily.fourth.posCell_allowed d w hl).1
      (Or.inl (Int.toNat_of_nonneg (IndexFamily.fourth.posRem_pos d w hl).le))
  have hRow : indexRow (Prod.map f f A) ((integralPath B.1 B.2).map f) = (0,0) := by
    have hh := indexRow_vanish_of_output (indexCells_allowed n j) (AdjoinRoot.mk_eq_zero.mp (hA j hji))
    rw [hj] at hh
    rw [← indexRow_map]
    exact Prod.ext
      (by simpa [show f (poly B.1 B.2) = 0 from hRoot] using map_dvd f hh.1)
      (by simpa [show f (poly B.1 B.2) = 0 from hRoot] using map_dvd f hh.2)
  have hCross : M.mul ((integralPath B.1 B.2).map f) = indexZeroBlock := by
    have hspan := indexSpan_height B
    rw [show B = _ from rfl,indexSpan_posCell .fourth d w (by change 15*(d:ℤ)<12*w; omega)] at hspan
    change 48*((K:ℤ)-2) ≤ 12*w-15*(d:ℤ) ∧ 12*w-15*(d:ℤ) < 48*((K:ℤ)-1) at hspan
    change M.mul ((U true K).map f) = _
    rw [show f = indexEval p e d (w,s) from rfl,indexForward_at h]
    have hh := indexRootProduct_add h (w-4*(K:ℤ)) s K m
    rw [show w-4*(K:ℤ)+4*(K:ℤ)=w by ring] at hh
    rw [← hh]
    apply indexEnd_pair_cover false h hd _ s (K+m)
    · simp only [Bool.false_eq_true,ite_false]; omega
    · simp only [Bool.false_eq_true,ite_false]
      push_cast
      change 17*(d:ℤ) ≤ 12*(w+4*(m:ℤ)) at hroom
      omega
  suffices hz : ∀ (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S),
      indexRow (Prod.map (g.comp f) (g.comp f) A) ((U false m).map (g.comp f)) = (0,0) by
    have hx (S : Type) [CommRing S] [IsLocalRing S] (g : IndexRootRing p e d →+* S) :=
      (indexRow_map (g.comp f) A (U false m)).trans (hz S g)
    exact Prod.ext (indexEqZero_of_locals _ (fun S _ _ g => congrArg Prod.fst (hx S g)))
      (indexEqZero_of_locals _ (fun S _ _ g => congrArg Prod.snd (hx S g)))
  intro S _ _ g
  let F := g.comp f
  have hAdj : (U false m).map F = (M.map g).adj := by
    rw [← Block.map_map,show f = indexEval p e d (w,s) from rfl,indexReverse_at h,Block.map_adj]
  have hc : (M.map g).mul ((integralPath B.1 B.2).map F) = indexZeroBlock := by
    rw [← Block.map_map,← Block.map_mul,hCross]
    simp [indexZeroBlock,Block.map]
  have ha : indexRow (Prod.map F F A) ((integralPath B.1 B.2).map F) = (0,0) := by
    rw [← Block.map_map]
    change indexRow (Prod.map g g (Prod.map f f A)) (((integralPath B.1 B.2).map f).map g) = _
    rw [← indexRow_map]
    rw [hRow]
    simp
  obtain ⟨l,k,hu⟩ := indexMiddle_pivot h P hp hd .fourth w s hLo hHi S g
  rw [hAdj]
  exact indexMiddle_charge _ _ _ l k hu hc ha

private theorem indexEndMiddle_two_tails (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%2=0) (hHi : 12*w+24 ≤ 16*(d:ℤ)) :
    let B := IndexFamily.fifth.negCell d w
    let H := height B.1 B.2
    let m := indexMoreSplit (17*(d:ℤ)) w
    ∃ a b : ℕ, m+a+b = H ∧
      (indexTail false m a).map (indexEval p e d (w,s)) = indexZeroBlock ∧
      (indexTail false (m+a) b).map (indexEval p e d (w,s)) = indexZeroBlock := by
  dsimp only
  let f := IndexFamily.fifth
  let B := f.negCell d w
  let H := height B.1 B.2
  let m := indexMoreSplit (17*(d:ℤ)) w
  let m₂ := indexMoreSplit (20*(d:ℤ)+100) w
  have h₁ := indexEnd_split_bounds (17*(d:ℤ)) w (by omega)
  have h₂ := indexEnd_split_bounds (20*(d:ℤ)+100) w (by omega)
  change _ ≤ 12*(w+4*(m:ℤ)) ∧ 12*(w+4*(m:ℤ)) ≤ _ at h₁
  change _ ≤ 12*(w+4*(m₂:ℤ)) ∧ 12*(w+4*(m₂:ℤ)) ≤ _ at h₂
  have hSpan := indexSpan_height B
  have hw' : f.parity w := hw
  rw [show B = f.negCell d w from rfl,indexSpan_negCell f d w (by dsimp [f,IndexFamily.right]; omega) hw'] at hSpan
  change 48*((H:ℤ)-2) ≤ 24*(d:ℤ)-12*w ∧ 24*(d:ℤ)-12*w < 48*((H:ℤ)-1) at hSpan
  have h12 : m ≤ m₂ := by omega
  have h2H : m₂ ≤ H := by omega
  let a := m₂-m
  let b := H-m₂
  have ha : m+a=m₂ := Nat.add_sub_of_le h12
  refine ⟨a,b,by rw [ha,Nat.add_sub_of_le h2H],?_,?_⟩
  · rw [indexTail_at_reverse h]
    have hz := indexEnd_pair_cover true h hd (w+4*(m:ℤ)) s a
      (by simp; omega) (by simp; dsimp [a]; omega)
    rw [hz]
    simp [Block.adj,indexZeroBlock]
  · rw [ha]
    let W := w+4*(m₂:ℤ)
    have hP : f.parity W := (f.parity_shift w (m₂:ℤ)).mpr hw'
    obtain ⟨j,r,hjr,hPair⟩ := f.contains_pair d b W (by omega)
      (by dsimp [W,f,IndexFamily.left]; omega) (by dsimp [W,b,f,IndexFamily.right]; omega) hP
    exact indexTail_root_zero h (by omega) (w,s) false m₂ b j r hjr hPair

theorem indexEnd_oneNeg_middle_twice (h : IndexRootParameters p e d) (he : e=(Nat.fib d).factorization p)
    (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d)
    (w : ℤ) (s : Bool) (hw : w%4=2 ∨ w%4=0 ∧ s=false)
    (hLo : 15*(d:ℤ)+24 ≤ 12*w) (hHi : 12*w+24 ≤ 16*(d:ℤ))
    (hCap : (w:ℝ) ≤ IndexFamily.fourth.windowHi n d)
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.fifth.negCell d w) :
    IndexEndDoubleCharged (indexCells n) i p e d (w,s) := by
  classical
  intro x hx hRx A Y hA hY
  let f := eval₂RingHom (indexRootReduce p (2*(2*e)) d) x
  let E := indexEarlier (indexCells n) i
  let Q := ∏ j ∈ E, indexGate (indexCells n j)
  let z : IndexMoreRing p e d := (p:IndexMoreRing p e d)^e
  let m := indexMoreSplit (17*(d:ℤ)) w
  let H := height (indexCells n i).1 (indexCells n i).2
  have hF (B : Packed.O[X]) : indexMoreOne p e d (f B) = indexEval p e d (w,s) B := by
    unfold indexMoreOne
    change indexMoreReduce p (2*(2*e)) e d _ (B.eval₂ (indexRootReduce p (2*(2*e)) d) x) = _
    unfold indexMoreOne at hx
    rw [indexMoreReduce_eval,hx]
    rfl
  have hsgn : (indexCells n i).1.positive = false := by rw [hi,IndexFamily.negCell_sign]
  have hUnitOr (j : IndexCellNumber n) (hj : j ∈ E) :
      IsUnit (f (indexGate (indexCells n j))) ∨ indexCells n j = indexPlusNegCell d w := by
    have hjs := (Finset.mem_filter.mp hj).2.2.trans hsgn
    have hC := indexGateCenter_eq_span (indexCells n j) w
    simp only [hjs,Bool.false_eq_true,ite_false] at hC
    have hs : 0 ≤ indexSpan (indexCells n j) := by unfold indexSpan; positivity
    rcases indexEnd_earlier h hd w s hw (by omega) hi hj (by omega) with hu|hh
    · exact Or.inl (indexMoreOne_unit _ ((hF _).symm ▸ hu))
    · exact Or.inr hh
  have hwe := indexEndPhase_even hw
  obtain ⟨a,b,hHeight,ha,hb⟩ := indexEndMiddle_two_tails h hd w s hwe hHi
  change m+a+b = _ at hHeight
  rw [← hi] at hHeight
  let L := indexTail false m a
  let T := indexTail false (m+a) b
  let A₀ := indexRow A (U false m)
  have hA₀ := indexEndMiddle_row h P hp hd w s hLo hHi hCap hi A hA
  change Prod.map (indexEval p e d (w,s)) (indexEval p e d (w,s)) A₀ = (0,0) at hA₀
  have hZ (b : Packed.O[X]) (hb : indexEval p e d (w,s) b=0) : z ∣ f b := by
    apply indexMoreReduce_kernel_dvd _ _ _ _ _
    change indexMoreOne p e d (f b) = 0
    exact (hF b).trans hb
  obtain ⟨u,hu⟩ := hZ A₀.1 (congrArg Prod.fst hA₀)
  obtain ⟨v,hv⟩ := hZ A₀.2 (congrArg Prod.snd hA₀)
  have hA0 : Prod.map f f A₀ = (z*u,z*v) := Prod.ext hu hv
  obtain ⟨B,hB⟩ := indexEnd_scale_of_zero x (w,s) hx L ha
  obtain ⟨C,hC⟩ := indexEnd_scale_of_zero x (w,s) hx T hb
  have hH : U false H = (U false m).mul (L.mul T) := by
    unfold H
    rw [← hHeight,show m+a+b=m+(a+b) by omega,indexU_factor,indexTail_add]
  have hRows : Prod.map f f (indexRow A (U false H)) =
      indexRow (indexRow (z*u,z*v) (B.scale z)) (C.scale z) := by
    rw [hH,indexRow_mul,indexRow_mul,indexRow_map,indexRow_map]
    change indexRow (indexRow (Prod.map f f A₀) (L.map f)) (T.map f) = _
    rw [hA0,hB,hC]
  have hz4 : z^4=0 := by
    dsimp [z]
    rw [← pow_mul,show e*4=2*(2*e) by omega]
    exact indexMoreRoot_pow_zero p (2*(2*e)) d
  have hz₁ : z*f (indexRow A (U false H)).1=0 := by
    calc
      _ = z^4*(indexRow (indexRow (u,v) B) C).1 := by
        rw [show f (indexRow A (U false H)).1 = _ from congrArg Prod.fst hRows]
        simp only [indexRow,Block.scale]
        ring
      _ = _ := by rw [hz4,zero_mul]
  have hz₂ : z*f (indexRow A (U false H)).2=0 := by
    calc
      _ = z^4*(indexRow (indexRow (u,v) B) C).2 := by
        rw [show f (indexRow A (U false H)).2 = _ from congrArg Prod.snd hRows]
        simp only [indexRow,Block.scale]
        ring
      _ = _ := by rw [hz4,zero_mul]
  have hz : z*(f Q*f Y)=0 := by
    rw [← map_mul,show Q = indexPrior (indexCells n) i from rfl,hY]
    unfold indexOut integralColumn
    rw [indexRow_choice,integralPath,hsgn]
    change z*f ((indexRow A (U false H)).1+
      (pick (indexCells n i).1 (indexCells n i).2:Packed.O[X])*(indexRow A (U false H)).2)=0
    rw [map_add,map_mul,mul_add,hz₁,mul_left_comm z,hz₂,mul_zero,zero_add]
  have hcancel : z^2*f Y=0 := by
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
        omega
      have hmi : (indexCells n i).1 = .oneNeg := by rw [hi]; rfl
      have hmj : (indexCells n j).1 = .eightNeg := by rw [hjEq]; rfl
      have hri : allowed .oneNeg (indexCells n i).2 := hmi ▸ indexCells_allowed n i
      have hrj : allowed .eightNeg (indexCells n j).2 := hmj ▸ indexCells_allowed n j
      have hx' : (poly .oneNeg (indexCells n i).2).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0 := by
        simpa only [indexGate,hmi] using hRx
      obtain ⟨M,hM⟩ := indexEnd_earlier_value h he hri hrj hrm x hx'
      change f (poly .eightNeg (indexCells n j).2) = _ at hM
      have hVal : f (indexGate (indexCells n j)) = z*M := by simpa only [indexGate,hmj] using hM
      have hProd : (∏ l ∈ E.erase j, indexGate (indexCells n l))*indexGate (indexCells n j) = Q :=
        Finset.prod_erase_mul _ _ hj
      rw [← hProd,map_mul,hVal] at hz
      apply M.isUnit.mul_left_inj.mp
      rw [zero_mul]
      apply hg.mul_left_inj.mp
      rw [zero_mul]
      linear_combination hz
    · have hQ : IsUnit (f Q) := by
        rw [show Q = _ from rfl,map_prod]
        exact IsUnit.prod_iff.mpr (fun j hj => (hUnitOr j hj).resolve_right (fun he' => hE ⟨j,hj,he'⟩))
      apply hQ.mul_left_inj.mp
      rw [zero_mul]
      linear_combination z*hz
  have hcancel' : (p:IndexMoreRing p e d)^(2*e)*f Y=0 := by
    have hExp : (p:IndexMoreRing p e d)^(2*e) = z^2 := by
      calc
        _ = (p:IndexMoreRing p e d)^(e*2) := congrArg (fun t : ℕ => (p:IndexMoreRing p e d)^t) (by omega)
        _ = _ := pow_mul _ _ _
    rw [hExp]
    exact hcancel
  change indexLiftReduce p (2*e) d (f Y) = 0
  rw [← indexMoreReduce_double p (2*e) d (by omega)]
  exact indexMore_cancel_scalar p _ (2*e) (2*e) d (by omega) h.prime_nat.ne_zero (f Y) hcancel'


end FibFrame.Gates
