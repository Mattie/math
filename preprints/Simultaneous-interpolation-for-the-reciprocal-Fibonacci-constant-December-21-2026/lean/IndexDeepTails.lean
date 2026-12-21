module

public import IndexDeepPower
public import IndexOriginPrefix

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexDeep_scale_of_zero (x : IndexDeepRing p e d) (j : IndexLabel)
    (hx : indexDeepOne p e d x = (indexRootPoint p e d j.1 j.2 : IndexRootRing p e d))
    (M : Block Packed.O[X]) (hM : M.map (indexEval p e d j) = indexZeroBlock) :
    ∃ B : Block (IndexDeepRing p e d), M.map (eval₂RingHom (indexRootReduce p (2*(2*(2*e))) d) x) =
      B.scale ((p:IndexDeepRing p e d)^e) := by
  let f := eval₂RingHom (indexRootReduce p (2*(2*(2*e))) d) x
  have hh (P : Packed.O[X]) : indexDeepOne p e d (f P) = indexEval p e d j P := by
    unfold indexDeepOne
    change indexMoreReduce p (2*(2*(2*e))) e d _ (P.eval₂ (indexRootReduce p (2*(2*(2*e))) d) x) = _
    unfold indexDeepOne at hx
    rw [indexMoreReduce_eval,hx]
    rfl
  let A := M.map f
  have hD (z : IndexDeepRing p e d) (hz : indexDeepOne p e d z = 0) :
      (p:IndexDeepRing p e d)^e ∣ z := indexMoreReduce_kernel_dvd _ _ _ _ _ hz
  have ha := hD A.a (by change indexDeepOne p e d (f M.a) = 0; rw [hh]; exact congrArg Block.a hM)
  have hb := hD A.b (by change indexDeepOne p e d (f M.b) = 0; rw [hh]; exact congrArg Block.b hM)
  have hc := hD A.c (by change indexDeepOne p e d (f M.c) = 0; rw [hh]; exact congrArg Block.c hM)
  have hd := hD A.d (by change indexDeepOne p e d (f M.d) = 0; rw [hh]; exact congrArg Block.d hM)
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  exact ⟨⟨a,b,c,d⟩,Block.ext_parts ha hb hc hd⟩

private theorem indexDeep_four_tails (h : IndexRootParameters p e d) (hd : 400 < d)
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

def indexDeepStart (d : ℕ) (w : ℤ) (near : Bool) : ℕ :=
  if near then indexEndTripleTrim d w else indexOriginSplit d w

/-- Retain four zero products beginning near d/3 or five beginning near d/6. -/
theorem indexDeep_tails (h : IndexRootParameters p e d) (hd : 400 < d)
    (w : ℤ) (s near : Bool) (hw : w%2=0) (hLo : 12*w+24 ≤ 8*(d:ℤ))
    (hHi : near=false → 12*w+24 ≤ 3*(d:ℤ))
    (x : IndexDeepRing p e d)
    (hx : indexDeepOne p e d x = (indexRootPoint p e d w s : IndexRootRing p e d)) :
    let k := indexDeepStart d w near
    let B := IndexFamily.fifth.negCell d w
    let f := eval₂RingHom (indexRootReduce p (2*(2*(2*e))) d) x
    let z := (p:IndexDeepRing p e d)^e
    ∃ a : ℕ, k+a = height B.1 B.2 ∧ ∃ T : Block (IndexDeepRing p e d),
      (indexTail false k a).map f = T.scale (z^(if near then 4 else 5)) := by
  dsimp only
  let f := eval₂RingHom (indexRootReduce p (2*(2*(2*e))) d) x
  let z := (p:IndexDeepRing p e d)^e
  let k := indexEndTripleTrim d w
  obtain ⟨a,b,c,t,hH,ha,hb,hc,ht⟩ := indexDeep_four_tails h hd w s hw hLo
  change k+a+b+c+t = _ at hH
  obtain ⟨A,hA⟩ := indexDeep_scale_of_zero x (w,s) hx _ ha
  obtain ⟨B,hB⟩ := indexDeep_scale_of_zero x (w,s) hx _ hb
  obtain ⟨C,hC⟩ := indexDeep_scale_of_zero x (w,s) hx _ hc
  obtain ⟨D,hD⟩ := indexDeep_scale_of_zero x (w,s) hx _ ht
  let T := ((A.mul B).mul C).mul D
  have hT : (indexTail false k (a+b+c+t)).map f = T.scale (z^4) := by
    unfold T f z k
    rw [indexTail_add,indexTail_add,indexTail_add]
    simp only [Nat.add_assoc,Block.map_mul] at hA hB hC hD ⊢
    rw [hA,hB,hC,hD,Block.scale_mul,Block.scale_mul,Block.scale_mul]
    exact congrArg (fun t => T.scale t) (show z*z*z*z=z^4 by ring)
  cases near
  case true =>
    refine ⟨a+b+c+t,?_,T,hT⟩
    change k+(a+b+c+t) = _
    omega
  case false =>
    specialize hHi rfl
    let m := indexOriginSplit d w
    let F := IndexFamily.firstEven.negCell d w
    let J := height F.1 F.2
    have hJ := indexSpan_height F
    rw [show F = _ from rfl,indexSpan_negCell .firstEven d w (by change 12*w<6*(d:ℤ);omega) hw] at hJ
    change 48*((J:ℤ)-2) ≤ 6*(d:ℤ)-12*w ∧ 6*(d:ℤ)-12*w < 48*((J:ℤ)-1) at hJ
    obtain ⟨hm,hZ⟩ := indexNeg_short_tail h (by omega) .firstEven w s hw
      (by change 12*w+24≤4*(d:ℤ);omega) (by change 12*w<6*(d:ℤ);omega)
    change m ≤ J at hm
    change (indexTail false m (J-m)).map (indexEval p e d (w,s)) = indexZeroBlock at hZ
    have hk := indexTrim_bounds (8*(d:ℤ)-12*w) (by omega)
    change 48*(k:ℤ) ≤ _ ∧ _ < 48*((k:ℤ)+6) at hk
    have hJk : J ≤ k := by omega
    have hZ' : (indexTail false m (k-m)).map (indexEval p e d (w,s)) = indexZeroBlock := by
      rw [show k-m=J-m+(k-J) by omega,indexTail_add,Block.map_mul,hZ,indexBlock_zero_mul]
    obtain ⟨E,hE⟩ := indexDeep_scale_of_zero x (w,s) hx _ hZ'
    refine ⟨k-m+(a+b+c+t),?_,E.mul T,?_⟩
    · change m+(k-m+(a+b+c+t)) = _
      omega
    · change (indexTail false m (k-m+(a+b+c+t))).map f = (E.mul T).scale (z^5)
      rw [indexTail_add,Block.map_mul,show m+(k-m)=k by omega,hT,hE,Block.scale_mul]
      exact congrArg (fun t => (E.mul T).scale t) (show z*z^4=z^5 by ring)

end FibFrame.Gates
