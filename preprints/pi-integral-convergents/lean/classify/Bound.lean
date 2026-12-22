module

public import classify.FastProof
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace PiFractions
open Finset Real PiIntegral

def boundOK (k : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => let n := fastNum (k-i) i
           decide (0 < n ∧ n ≤ 2^(7*k+1)) && boundOK k i

def tableOK : ℕ → Bool
  | 0 => true
  | k+1 => boundOK (k+1) (k+2) && tableOK k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table : tableOK 64 = true := by decide +kernel

theorem fast_bound (a b : ℕ) (h : 1 ≤ a+b) (hk : a+b ≤ 64) :
    0 < fastNum a b ∧ fastNum a b ≤ 2^(7*(a+b)+1) := by
  have pass (n : ℕ) (hn : tableOK n = true) (hl : a+b ≤ n) :
      boundOK (a+b) (a+b+1) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [tableOK, Bool.and_eq_true] at hn
      rcases hl.eq_or_lt with eq|lt
      · rw [eq]; exact hn.1
      · exact ih hn.2 (by omega)
  have step (n : ℕ) (hn : boundOK (a+b) n = true) (hl : b < n) :
      0 < fastNum a b ∧ fastNum a b ≤ 2^(7*(a+b)+1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [boundOK, Bool.and_eq_true, decide_eq_true_eq] at hn
      by_cases he : n = b
      · subst n
        simpa using hn.1
      · exact ih hn.2 (by omega)
  exact step _ (pass _ table hk) (by omega)

end PiFractions
