module

public import VisibleRule
public import Universal

@[expose] public section

/-! Recover the original low triangle with a clean guard. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

def guardPart (b : ℕ → ℤ) (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | m+1 => guardPart b (j+1) m + 3^m*b j

def guardBits (b : ℕ → ℤ) (J j : ℕ) :=
  3^j * guardPart b j (J-j)

variable {J n j h : ℕ} {w y c d z : ℤ} {W b : ℕ → ℤ}

lemma partWord (hb : ∀ j < J, 0 ≤ b j ∧ b j ≤ 1) {m : ℕ} (h : j+m ≤ J) :
    Word m (guardPart b j m) := by
  induction m generalizing j with
  | zero => exact Word.zero _
  | succ m ih =>
    rw [guardPart]
    have r := hb j (by omega)
    exact (ih (j:=j+1) (by omega)).join (single r.1 r.2)

lemma guardWord (hb : ∀ j < J, 0 ≤ b j ∧ b j ≤ 1) (hj : j ≤ J) :
    Word J (guardBits b J j) := by
  unfold guardBits
  simpa only [Nat.add_sub_of_le hj] using
    (partWord hb (m:=J-j) (j:=j) (by omega)).shift j

lemma guardStep (b : ℕ → ℤ) (hj : j < J) :
    3*guardBits b J j = guardBits b J (j+1) + 3^J*b j := by
  rw [guardBits,guardBits,show J-j=J-(j+1)+1 by omega,guardPart]
  have a : (3:ℤ)^(j+1)*3^(J-(j+1))=3^J := by rw [←pow_add,Nat.add_sub_of_le hj]
  rw [←mul_assoc,←pow_succ',mul_add,←mul_assoc,a]

theorem patternStep (w y c : ℤ) (j : ℕ) :
    Pattern w y c (j+1) = 3*Pattern w y c j + (y-2*w+slope j*c) := by
  unfold Pattern
  rw [nextA,← two,← slopeStep]
  ring

lemma guardPattern (h : ∀ j < J, W (j+1)-3*W j ≡ d+b j+slope j*c [ZMOD (3:ℤ)^n])
    (hj : j ≤ J) :
    Pattern (guardBits b J 0 + 3^J*W 0) (2*guardBits b J 0 + 3^J*(d+2*W 0)) (3^J*c) j ≡
      guardBits b J j + 3^J*W j [ZMOD (3:ℤ)^(J+n)] := by
  induction j with
  | zero => simp [Pattern,aa,cc,curve,Erdos406Runs.FirstZeroLow.A]
  | succ j ih =>
    rw [patternStep]
    apply ((ih (by omega)).mul_left 3).add_right _ |>.trans
    have e := h j hj
    obtain ⟨q,e⟩ := e.dvd
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-q,?_⟩
    rw [pow_add]
    linear_combination -(3:ℤ)^J * e - guardStep b hj

lemma Visible.move (hz : Visible h (J+n) z y) {v : ℤ}
    (hv : Word J v) (he : y ≡ v+3^J*w [ZMOD (3:ℤ)^(J+n)]) :
    Visible (h+J) n z w := by
  obtain ⟨l,hl,hz⟩ := visible_iff.mp hz
  refine visible_iff.mpr ⟨_,hl.join hv,?_⟩
  have e := (he.mul_left' (c:=(3:ℤ)^h)).add_left l
  rw [← pow_add] at e
  rw [pow_add _ h J,mul_assoc (3^h),add_assoc l,←mul_add,add_assoc h]
  exact hz.trans e

lemma shiftCut {a p : ℕ} {x : ℤ} (ok : Interior a p J (J+n) x (3^J*c)) :
    Interior a (p+J) J n x c := by
  obtain ⟨hx,hp,S,q,eq,lo,hi⟩ := ok
  refine ⟨hx,by omega,S,q,?_,?_,?_⟩
  · rw [add_assoc p, pow_add _ p J, mul_assoc]
    exact eq
  · have : (3:ℤ)^p ≤ 3^(p+J) := pow_le_pow_right₀ (by decide) (by omega)
    omega
  · exact hi.trans (pow_le_pow_right₀ (by decide) (by omega))

theorem guarded {a p : ℕ} {x : ℤ} (all : Realizes a p J (J+n) x (3^J*c))
    (pass : Shape J n c W) (N : ℕ) :
    ∃ e > N, AtPower a e x ∧ ∀ j ≤ J, Visible (height a+(p+J)) n (actual a e j) (W j) := by
  obtain ⟨d,b,hb⟩ := pass
  obtain ⟨e,he,hx,_,hw⟩ := all (guardBits b J 0+3^J*W 0)
    (2*guardBits b J 0 + 3^J*(d+2*W 0)) N 0
  refine ⟨e,he,hx,?_⟩
  intro j hj
  rw [← add_assoc]
  exact (hw j hj).move (guardWord (fun i hi => (hb i hi).1) hj)
    (guardPattern (fun i hi => (hb i hi).2) hj)

end Erdos406Runs.Intervals
