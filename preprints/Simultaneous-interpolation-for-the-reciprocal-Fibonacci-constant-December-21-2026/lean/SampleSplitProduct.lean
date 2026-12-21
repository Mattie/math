module

public import SampleSplitGateArithmetic
public import SampleGatePath
public import IndexGateNest

@[expose] public section

noncomputable section
namespace FibonacciSample
open Matrix Polynomial FibFrame FibFrame.Gates FibonacciPrimary FibonacciMass Finset
open FibFrame.Packed (O)
set_option maxHeartbeats 900000

theorem split_eval_forward (a h : ℕ) :
    (U true h).map (evalAt (a+2*h)) = pathBlock a h := by
  have he (x : O) : Polynomial.evalRingHom x = Polynomial.eval₂RingHom (RingHom.id O) x := by
    apply Polynomial.ringHom_ext
    · intro z
      simp
    · simp
  have hp := U_forward_path (RingHom.id O) (pointO a) h
  simp only [RingHom.id_apply,← he,← pointO_shift] at hp
  rw [show evalAt (a+2*h) = Polynomial.evalRingHom (pointO (a+2*h)) by rfl,hp]
  clear hp
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [indexBlockProduct,pathBlock,ih]
    rfl

theorem split_row_square {a h p e r s : ℕ} (hr : allowed .sixOther r)
    (hs : allowed .eightPos s) (h₁ : height .sixOther r ≤ h) (h₂ : height .eightPos s ≤ h)
    (A : O[X] × O[X]) (hAr : gateCondition A (.sixOther,r))
    (hAs : gateCondition A (.eightPos,s))
    (hrZ : (poly .sixOther r).eval₂ (reduce p e) (evenPoint (ZMod (p^e)) (a+2*h)) = 0)
    (hsZ : (poly .eightPos s).eval₂ (reduce p e) (evenPoint (ZMod (p^e)) (a+2*h)) = 0) :
    ∀ i, ((p^e:ℕ):O)^2 ∣
      (![evalAt (a+2*h) A.1,evalAt (a+2*h) A.2] ᵥ* (pathBlock a h).mat) i := by
  let T : Finset (Mode × ℕ) := {(.sixOther,r),(.eightPos,s)}
  have hD (i : Mode × ℕ) : i ∈ T → gateCondition A i := by
    intro hi
    simp only [T,mem_insert,mem_singleton] at hi
    exact hi.elim (fun e => e.symm ▸ hAr) (fun e => e.symm ▸ hAs)
  have hAllowed (i : Mode × ℕ) : i ∈ T → allowed i.1 i.2 := by
    intro hi
    simp only [T,mem_insert,mem_singleton] at hi
    exact hi.elim (fun e => e.symm ▸ hr) (fun e => e.symm ▸ hs)
  have hpos (i : Mode × ℕ) : i ∈ T → i.1.positive = true := by
    intro hi
    simp only [T,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> rfl
  have hheight (i : Mode × ℕ) : i ∈ T → height i.1 i.2 ≤ h := by
    intro hi
    simp only [T,mem_insert,mem_singleton] at hi
    exact hi.elim (fun e => e.symm ▸ h₁) (fun e => e.symm ▸ h₂)
  have hprod := indexRow_product (A:=A) true h T hAllowed hpos hheight hD
  have ht : (∏ i ∈ T, poly i.1 i.2) = poly .sixOther r * poly .eightPos s := by simp [T]
  rw [ht] at hprod
  let E := evalAt (a+2*h)
  let H : O := (p^e:ℕ)
  have hz (P : O[X]) (hP : P.eval₂ (reduce p e) (evenPoint (ZMod (p^e)) (a+2*h)) = 0) :
      H ∣ E P := by
    unfold H
    rw [Nat.cast_pow]
    apply (reduce_zero_iff _).mp
    have he : (reduce p e).comp E = Polynomial.eval₂RingHom (reduce p e)
        (evenPoint (ZMod (p^e)) (a+2*h)) := by
      apply Polynomial.ringHom_ext
      · intro x
        simp [E,evalAt]
      · simp [E,evalAt,pointO_mod]
    change ((reduce p e).comp E) P = 0
    rwa [he]
  have hmul : H^2 ∣ E (poly .sixOther r * poly .eightPos s) := by
    rw [map_mul,pow_two]
    exact mul_dvd_mul (hz _ hrZ) (hz _ hsZ)
  have hmap := indexRow_map E A (U true h)
  rw [split_eval_forward] at hmap
  intro i
  fin_cases i
  · have hh := congrArg Prod.fst hmap
    change E (indexRow A (U true h)).1 = _ at hh
    change H^2 ∣ _
    have hdv := hmul.trans (map_dvd E hprod.1)
    rw [hh] at hdv
    simpa [indexRow,Block.mat,vecMul,Fin.sum_univ_two,E] using hdv
  · have hh := congrArg Prod.snd hmap
    change E (indexRow A (U true h)).2 = _ at hh
    change H^2 ∣ _
    have hdv := hmul.trans (map_dvd E hprod.2)
    rw [hh] at hdv
    simpa [indexRow,Block.mat,vecMul,Fin.sum_univ_two,E] using hdv

end FibonacciSample
