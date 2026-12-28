module

public import BroadSpectrum

@[expose] public section

/-! The exceptional layer. A single arithmetic progression works for
infinitely many rows at once, without any chosen cut. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Erdos406Runs.FirstZeroLow
open Erdos406Runs.FirstZeroPowers Erdos406Runs.FirstZeroLift

private def residue : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1,e => (residue k (e/2)^2 * 4^(e%2)) % 3^19

private lemma read_residue (k e : ℕ) (h : e < 2^k) :
    4^e ≡ residue k e [MOD 3^19] := by
  induction k generalizing e with
  | zero =>
    rw [show e = 0 by omega]
    rfl
  | succ k ih =>
    rw [pow_succ] at h
    have a := ((ih (e/2) (by omega)).pow 2).mul_right (4^(e%2))
    rw [←pow_mul,←pow_add,show e/2*2+e%2=e by omega] at a
    rw [residue]
    exact a.trans (Nat.mod_mod ..).symm

def exceptionExponent (t : ℕ) : ℕ := 82558359 + 3^18*t

private theorem progression {b p : ℕ} (t : ℕ) (hb : b < 2^29) (hp : p < 2^29)
    (rb : residue 29 b ≡ 516740959 [MOD 3^19]) (rp : residue 29 p ≡ 1 [MOD 3^19]) :
    4^(b+p*t) ≡ 516740959 [MOD 3^19] := by
  have u := (read_residue 29 b hb).trans rb
  have v := (read_residue 29 p hp).trans rp
  rw [pow_add,pow_mul]
  simpa only [one_pow,mul_one] using u.mul (v.pow t)

private lemma exception_residue (t : ℕ) :
    4^(exceptionExponent t) ≡ 516740959 [MOD 3^19] :=
  progression (b:=82558359) (p:=3^18) t (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private def expr (U j : ℕ) : ℕ := U + 3^5*A j*U^2 + 3^5*3^4*B j*U^3

private theorem expr_shift (U j : ℕ) (h : 9 ≤ j) :
    expr U (j+1) ≡ expr U j [MOD 3^14] := by
  obtain ⟨r,hr⟩ := Nat.pow_dvd_pow 3 h
  have eq : expr U (j+1) = expr U j + 3^14*(r*U^2+3^4*r*(1+8*A j)*U^3) := by
    rw [expr,expr,up,upB,hr]
    ring
  rw [eq]
  exact Nat.add_mul_mod_self_left ..

private theorem expr_low (j : ℕ) :
    expr 2126506 j ≡ expr 2126506 (min j 9) [MOD 3^14] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : j < 9
    · rw [min_eq_left (by omega : j+1 ≤ 9)]
    rw [min_eq_right (by omega : 9 ≤ j+1)]
    rw [min_eq_right (by omega : 9 ≤ j)] at ih
    exact (expr_shift _ _ (by omega)).trans ih

private lemma expr_clean (j : ℕ) (hj : j ≤ 9) : CleanTo 14 (expr 2126506 j : ℤ) := by
  apply clean_at
  intro i hi
  interval_cases j <;> interval_cases i <;> decide +kernel

private lemma all_exception_rows {e : ℕ} (h : 4^e ≡ 516740959 [MOD 3^19]) :
    lowBlock 5 e = 13 ∧ ∀ j, CleanTo 14 (actual 5 e j) := by
  have v := Nat.mod_add_div (4^e) (3^19)
  rw [show 4^e%3^19=516740959%3^19 from h] at v
  let u := 4^e/3^19
  let U := 2126506 + 3^14*u
  have he : 4^e = 1+3^5*U := by
    rw [←v]
    change 516740959+3^19*u = 1+3^5*(2126506+3^14*u)
    ring
  constructor
  · rw [lowBlock,actual,Nat.pow_zero,Nat.mul_one,Nat.add_zero,he,Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3^5)]
    exact_mod_cast (show U%3^5 = 13 by dsimp only [U]; omega)
  intro j
  have h0 : actual 5 e j = normalized 5 U j := by
    rw [actual,Nat.pow_mul,he]
    rfl
  have hU : U ≡ 2126506 [MOD 3^14] := Nat.add_mul_mod_self_left ..
  have hc : expr U j ≡ expr 2126506 j [MOD 3^14] :=
    (hU.add ((hU.pow 2).mul_left _)).add ((hU.pow 3).mul_left _)
  have hw : normalized 5 U j ≡ expr U j [MOD 3^14] := by
    obtain ⟨r,hr⟩ := normalizedExpansion (by decide : 1 ≤ 5) U j
    rw [hr]
    exact Nat.add_mul_mod_self_left ..
  rw [h0]
  apply clean_congr (expr_clean _ (min_le_right j 9))
  have hh := ((hw.trans hc).trans (expr_low j)).symm
  unfold Int.ModEq
  exact_mod_cast (show expr 2126506 (min j 9)%3^14 = normalized 5 U j%3^14 from hh)

theorem exception_chain (t : ℕ) : Layer 5 (exceptionExponent t) ∧
    lowBlock 5 (exceptionExponent t) = 13 ∧ ∀ j, CleanTo 14 (actual 5 (exceptionExponent t) j) := by
  refine ⟨?_,all_exception_rows (exception_residue t)⟩
  unfold Layer exceptionExponent
  omega

end Erdos406Runs.Intervals.Long.Gap
