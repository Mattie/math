module

public import Copies

@[expose] public section

/-! The three multiplicities below the interval. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Layout
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

open Erdos406Runs.FirstZeroLow
variable {J n G j : ℕ} {P : ℤ} {u : ℕ → ℤ}

def offset (t : Triple) : ℤ :=
  if t.1 = t.2.2 then 0 else if t.1 = t.2.1 ∨ t.2.1 = t.2.2 then 0 else 3

def tripleCoeff (j : ℕ) (t : Triple) :=
  offset t + 6 * aa j * crossMult t + (B j:ℤ) * triMult t

lemma lone (hj : j ≤ J) : Word (span J n) (B j) := by
  cases j with
  | zero => simpa [B,A] using Word.zero (span J n)
  | succ i =>
    have eq : (B (i+1):ℤ) = 1 + 3^(i+2)*aa i := by
      rw [coeff]
      have h := four (i+1)
      rw [nextA,← two] at h
      rw [nextA,pow_add,←two]
      linear_combination 2*h
    rw [eq]
    have w := (Word.one (show 0 < i+2 by omega)).join (word3 i)
    exact w.pad (by unfold span; omega)

lemma tripleWord (hj : j ≤ J) (t : Triple) : Word (span J n) (tripleCoeff j t) := by
  have l : 6 * aa j + 3 * (B j:ℤ) = 3^(j+1) * aa j := by
    rw [coeff,pow_succ,←two]
    linear_combination 6 * four j
  have r : 3 + 18*aa j + 6*(B j:ℤ) = 3^(2*j+1) := by
    rw [coeff,pow_succ,mul_comm 2 j,pow_mul,←two]
    linear_combination 12 * four j
  unfold tripleCoeff offset crossMult triMult
  split
  · simpa only [mul_zero,add_zero,zero_add,mul_one] using lone (n:=n) hj
  · split
    · rw [show 0+6*aa j*1+(B j:ℤ)*3=3^(j+1)*aa j by linarith only [l]]
      exact ((word3 j).shift _).pad (by unfold span; omega)
    · rw [show 3+6*aa j*3+(B j:ℤ)*6=3^(2*j+1) by linarith only [r]]
      exact (power3 _).pad (by unfold span; omega)

variable (d : Layout J n G P)
def initial (u : ℕ → ℤ) := d.beforeTerms offset + 3*d.lowCopies u

def beforeRow (u : ℕ → ℤ) (j : ℕ) :=
  d.beforeTerms (tripleCoeff j) + 3*3^j*d.lowCopies u

lemma beforeWord (ok : ∀ i ∈ ports G, Word n (u i)) (hj : j ≤ J) :
    Word (startAt G) (d.beforeRow u j) := by
  have w := wordSum₂ (f:=tripleCoeff j) (g:=fun p => 3*3^j*u p.2)
    d.triples d.copiesApart d.copyTriples d.before d.copyEnd
    (fun t _ => tripleWord hj t) (d.copyFit ok hj)
  have z := w.pad (show 100*G ≤ startAt G by unfold startAt; omega)
  simpa only [beforeRow, beforeTerms, lowCopies, mul_sum,mul_assoc] using z

lemma initialWord (ok : ∀ i ∈ ports G, Word n (u i)) :
    Word (startAt G) (d.initial u) := by
  simpa [initial,beforeRow,beforeTerms,tripleCoeff,aa,B,A] using d.beforeWord ok (Nat.zero_le J)

lemma expand (u : ℕ → ℤ) (j : ℕ) :
    d.beforeRow u j =
      d.initial u + 6*aa j*(d.beforeTerms crossMult+d.lowCopies u) +
        (B j:ℤ)*d.beforeTerms triMult := by
  have eq : d.beforeTerms (tripleCoeff j) = d.beforeTerms offset +
      6*aa j*d.beforeTerms crossMult + (B j:ℤ)*d.beforeTerms triMult := by
    simp only [beforeTerms,tripleCoeff,add_mul,sum_add_distrib,mul_assoc,mul_sum]
  rw [beforeRow,eq,initial,←two]
  ring

end Erdos406Runs.Intervals.Layout
