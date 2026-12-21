module

public import IndexDeepStatement

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
open Polynomial FibonacciMass
namespace FibFrame.Gates

variable {p e d n : ℕ}

theorem indexDeep_root (h : IndexRootParameters p e d)
    (C : Cell) (hC : C.1 = .oneNeg) (ha : allowed C.1 C.2)
    (a : IndexLabel) (x : IndexMoreRing p e d)
    (hx : indexMoreOne p e d x = (indexRootPoint p e d a.1 a.2 : IndexRootRing p e d))
    (hg : (indexGate C).eval₂ (indexRootReduce p (2*(2*e)) d) x = 0) :
    ∃ y : IndexDeepRing p e d, indexDeepFour p e d y = x ∧
      indexDeepOne p e d y = (indexRootPoint p e d a.1 a.2 : IndexRootRing p e d) ∧
      (indexGate C).eval₂ (indexRootReduce p (2*(2*(2*e))) d) y = 0 := by
  have h₀ : indexEval p e d a (indexGate C) = 0 := by
    have hs := congrArg (indexMoreOne p e d) hg
    unfold indexMoreOne at hs hx
    rw [map_zero,indexMoreReduce_eval,hx] at hs
    exact hs
  have hu : ¬p ∣ indexParentDegree C.1 C.2 := by
    rw [hC]
    simp only [indexParentDegree,Mode.slope,split]
    exact h.prime_two
  exact indexDeep_lift (indexGate C) a x hx hg (indexLift_parent_derivative h ha hu a h₀)

private theorem indexDeep_divisible (h : IndexRootParameters p e d)
    (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs) (hd : 400 < d)
    (w : ℤ) (s near : Bool) (hw : w%2=0)
    (hHi : near=false → 12*w+24 ≤ 3*(d:ℤ))
    (hCut : near=false → (w ≤ -2 ∨ 2 ≤ w) ∧ (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hsgn : (indexCells n i).1.positive=false)
    (A V : Packed.O[X] × Packed.O[X])
    (hA : ∀ j : IndexCellNumber n, j < i → indexOutput (indexCells n) A j = 0)
    (hV : let F := ∏ j ∈ indexEarlierLow (indexCells n) i (indexDeepStart d w near), indexGate (indexCells n j)
          indexRow A (U false (indexDeepStart d w near)) = (F*V.1,F*V.2))
    (x : IndexDeepRing p e d)
    (hx : indexDeepOne p e d x = (indexRootPoint p e d w s : IndexRootRing p e d)) :
    let z := (p:IndexDeepRing p e d)^e
    let f := eval₂RingHom (indexRootReduce p (2*(2*(2*e))) d) x
    z^(if near then 0 else 1) ∣ f V.1 ∧ z^(if near then 0 else 1) ∣ f V.2 := by
  cases near
  case true => simp only [ite_true,pow_zero,one_dvd,and_self]
  case false =>
    have hv := indexOrigin_prefix_row h P hp hd w s hw (hCut rfl).1 (hHi rfl) (hCut rfl).2
      hsgn A hA V hV
    have hD (B : Packed.O[X]) (hb : indexEval p e d (w,s) B = 0) :
        (p:IndexDeepRing p e d)^e ∣ B.eval₂ (indexRootReduce p (2*(2*(2*e))) d) x := by
      apply indexMoreReduce_kernel_dvd _ _ e _ (by omega)
      unfold indexDeepOne at hx
      rw [indexMoreReduce_eval,hx]
      exact hb
    simp only [Bool.false_eq_true,ite_false,pow_one]
    exact ⟨hD _ (congrArg Prod.fst hv),hD _ (congrArg Prod.snd hv)⟩

private theorem indexDeep_end_aux {N : ℕ} (cells : Fin N → Cell) (hinj : Function.Injective cells)
    (hall : ∀ j, allowed (cells j).1 (cells j).2) (h : IndexRootParameters p e d)
    (he : e = (Nat.fib d).factorization p)
    (hd : 400 < d) (w : ℤ) (s near clean : Bool) (hw : w%2=0)
    (hLo : 12*w+24 ≤ 8*(d:ℤ)) (hHi : near=false → 12*w+24 ≤ 3*(d:ℤ))
    {i : Fin N} (hi : cells i = IndexFamily.fifth.negCell d w)
    (hDiv : ∀ (A V : Packed.O[X] × Packed.O[X])
      (_hA : ∀ j : Fin N, j < i → indexOutput cells A j = 0)
      (_hV : let F := ∏ j ∈ indexEarlierLow cells i (indexDeepStart d w near), indexGate (cells j)
          indexRow A (U false (indexDeepStart d w near)) = (F*V.1,F*V.2))
      (x : IndexDeepRing p e d)
      (_hx : indexDeepOne p e d x = (indexRootPoint p e d w s : IndexRootRing p e d)),
    let z := (p:IndexDeepRing p e d)^e
    let f := eval₂RingHom (indexRootReduce p (2*(2*(2*e))) d) x
    z^(if near then 0 else 1) ∣ f V.1 ∧ z^(if near then 0 else 1) ∣ f V.2)
    (hE : ∀ j ∈ indexEarlierHigh cells i (indexDeepStart d w near),
      IndexDeepMatch p e d (w,s) (cells i).2 (indexDeepBad d w s near clean) (cells j))
    (t : ℕ) (ht : t ≤ 2*(2*e))
    (hBill : e*indexDeepBill near clean+t=e*((if near then 0 else 1)+(if near then 4 else 5))) :
    IndexDeepCharged cells i p e d (w,s) t ht := by
  classical
  intro x hx hg A Y hA hY
  have hMode : (cells i).1 = .oneNeg := by rw [hi]; rfl
  have hsgn : (cells i).1.positive=false := by rw [hMode]; rfl
  obtain ⟨y,hy,hy₁,hyG⟩ := indexDeep_root h (cells i) hMode (hall i)
    (w,s) x hx hg
  let k := indexDeepStart d w near
  let F := ∏ j ∈ indexEarlierLow cells i k, indexGate (cells j)
  let Q := ∏ j ∈ indexEarlierHigh cells i k, indexGate (cells j)
  let f := eval₂RingHom (indexRootReduce p (2*(2*(2*e))) d) y
  let z := (p:IndexDeepRing p e d)^e
  have hF : F ≠ 0 :=
    (monic_prod_of_monic _ _ (fun j _ => monic (cells j).1 (cells j).2)).ne_zero
  have hFQ : F*Q = indexPrior cells i := (indexEarlier_split cells i k).symm
  obtain ⟨⟨v,hv⟩,⟨u,hu⟩⟩ := indexEarlierLow_row hinj hall i k A hA
  let V := (v,u)
  have hV : indexRow A (U false k) = (F*V.1,F*V.2) := by
    rw [← hsgn]
    exact Prod.ext hv hu
  have hDV := hDiv A V hA hV y hy₁
  obtain ⟨a,ha,B,hB⟩ := indexDeep_tails h hd w s near hw hLo hHi y hy₁
  rw [← hi] at ha
  let T := indexTail false k a
  have hFld := indexDeep_divide_before (cells i) k a ha hsgn A V F Q Y hF hV (by rw [hFQ,hY])
  have hDy := indexDeep_dvd_row f V T _ Q Y hFld z
    (if near then 0 else 1) (if near then 4 else 5) hDV B hB
  have hQ := indexDeep_prior_cost cells hinj hall h hd he
    y (a:=(w,s)) hy₁ hMode hyG k _ _ (indexDeepBad_card d w s near clean)
      hE
  let l := (if near then 0 else 1)+(if near then 4 else 5)
  have hm : e*l ≤ 2*(2*(2*e)) := by unfold l; cases near <;> simp <;> omega
  have hz : (p:IndexDeepRing p e d)^(e*l) ∣ f Q * f Y := by
    rw [pow_mul (p:IndexDeepRing p e d) e l]
    exact hDy
  have hcancel := indexDeep_cancel h.prime_nat.ne_zero (f Y) (f Q)
    (e*indexDeepBill near clean) t (e*l) ht hBill hm hQ hz
  have hEval : indexDeepFour p e d (f Y) = Y.eval₂ (indexRootReduce p (2*(2*e)) d) x := by
    change indexLiftReduce p (2*(2*e)) d (Y.eval₂ (indexRootReduce p (2*(2*(2*e))) d) y) = _
    unfold indexDeepFour at hy
    rw [indexLiftReduce_eval,hy]
  rwa [hEval] at hcancel

theorem indexDeep_end (h : IndexRootParameters p e d)
    (he : e = (Nat.fib d).factorization p) (P : IndexPivotData) (hp : ¬p ∣ P.c.natAbs)
    (hd : 400 < d) (w : ℤ) (s near clean : Bool) (hw : w%2=0)
    (hT : clean=true → indexTailEightPhase d w s)
    (hLo : 12*w+24 ≤ 8*(d:ℤ)) (hHi : near=false → 12*w+24 ≤ 3*(d:ℤ))
    (hCut : near=false → (w ≤ -2 ∨ 2 ≤ w) ∧ (w:ℝ) ≤ 2*(Mode.onePos.cutoff:ℝ)*n)
    {i : IndexCellNumber n} (hi : indexCells n i = IndexFamily.fifth.negCell d w)
    (t : ℕ) (ht : t ≤ 2*(2*e))
    (hBill : e*indexDeepBill near clean+t=e*((if near then 0 else 1)+(if near then 4 else 5))) :
    IndexDeepCharged (indexCells n) i p e d (w,s) t ht := by
  have hsgn : (indexCells n i).1.positive=false := by rw [hi]; rfl
  exact indexDeep_end_aux (indexCells n) (indexCells_inj n) (indexCells_allowed n)
    h he hd w s near clean hw hLo hHi hi
    (indexDeep_divisible h P hp hd w s near hw hHi hCut hsgn)
    (indexDeep_earlier h hd w s near clean hw hT hLo hHi hi) t ht hBill

end FibFrame.Gates
