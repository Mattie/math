module

public import AllWidthEndpoints
public import SharpFamily

@[expose] public section

/-! The uniform lower witness in both parities. Positive endpoint weights
start runs of ones and negative weights end them. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Endpoints Erdos406Runs.Witness

private def evenFixed (p : ℕ) : List End :=
  [(0,1), (4*p-2,-1), (6*p-1,-1), (8*p-1,-1)]

private def evenQuadratic (p : ℕ) : List End :=
  [(0,-1), (2*p-1,-1), (4*p,-1)]

private def evenLinear (p : ℕ) : List End :=
  [(2*p-1,1), (3*p-1,1), (4*p-1,1), (5*p-1,1), (6*p,1)]

private def oddFixed (p : ℕ) : List End :=
  [(0,1), (4*p-5,-1), (4*p-4,1), (4*p-3,-1), (6*p-3,-1),
    (8*p-3,-1), (8*p-2,1), (8*p-1,-1)]

private def oddQuadratic (p : ℕ) : List End :=
  [(0,-1), (2*p-2,-1), (2*p-1,1), (2*p,-1), (4*p+2,-1)]

private def oddLinear (p : ℕ) : List End :=
  [(2*p-2,1), (3*p-2,1), (4*p-2,1), (5*p-1,1), (6*p,1)]

private theorem even_columns {p j : ℕ} (hp : 2 ≤ p) (hj : j ≤ 4*p) (t : ℕ) :
    let es := evenFixed p ++ shift (2*j) (evenQuadratic p) ++ shift j (evenLinear p)
    0 ≤ column es t ∧ column es t ≤ 1 := by
  dsimp only
  simp only [column_append]
  rw [← scan_eq_column t (evenFixed p) (by simp [evenFixed, List.pairwise_cons]; omega),
    ← scan_eq_column t (shift (2*j) (evenQuadratic p))
      (by simp [evenQuadratic, shift, List.pairwise_cons]; omega),
    ← scan_eq_column t (shift j (evenLinear p))
      (by simp [evenLinear, shift, List.pairwise_cons]; omega)]
  simp [scan, evenFixed, evenQuadratic, evenLinear, shift]
  omega

private theorem odd_columns {p j : ℕ} (hp : 2 ≤ p) (hj : j ≤ 4*p-1) (t : ℕ) :
    let es := oddFixed p ++ shift (2*j) (oddQuadratic p) ++ shift j (oddLinear p)
    0 ≤ column es t ∧ column es t ≤ 1 := by
  dsimp only
  simp only [column_append]
  rw [← scan_eq_column t (oddFixed p) (by simp [oddFixed, List.pairwise_cons]; omega),
    ← scan_eq_column t (shift (2*j) (oddQuadratic p))
      (by simp [oddQuadratic, shift, List.pairwise_cons]; omega),
    ← scan_eq_column t (shift j (oddLinear p))
      (by simp [oddLinear, shift, List.pairwise_cons]; omega)]
  simp [scan, oddFixed, oddQuadratic, oddLinear, shift]
  omega

private theorem pow_vanish {m i : ℕ} (h : m ≤ i) :
    (3:ℤ)^i ≡ 0 [ZMOD (3:ℤ)^m] := by
  apply Int.modEq_of_dvd
  simpa using dvd_neg.mpr (pow_dvd_pow (3:ℤ) h)

private theorem even_family {p : ℕ} (hp : 2 ≤ p) :
    ∃ c : ℤ, c ≡ 8*(1+3^(2*p-1)) [ZMOD (3:ℤ)^(2*p)] ∧
      ∀ n, Works (4*p) n c := by
  let P := -powerSum (evenQuadratic p)
  have hP : P = 1+3^(2*p-1)+3^(4*p) := by
    simp [P, evenQuadratic, powerSum, value]
    ring
  refine ⟨8*P, ?_, fun n => ?_⟩
  · rw [hP]
    have h := ((pow_vanish (m := 2*p) (i := 4*p) (by omega)).add_left
      (1+3^(2*p-1))).mul_left 8
    simpa using h
  · have hm : total (evenFixed p++evenQuadratic p++evenLinear p) = 0 := by
      norm_num [total, value, evenFixed, evenQuadratic, evenLinear]
    exact ⟨-value (evenFixed p++evenQuadratic p++evenLinear p) aa,
      4*P-powerSum (evenLinear p), fun j hj => clean_row_of_groups hm (even_columns hp hj)⟩

private theorem odd_family {p : ℕ} (hp : 2 ≤ p) :
    ∃ c : ℤ, c ≡ 8*(1+3^(2*p-1-1)) [ZMOD (3:ℤ)^(2*p-1)] ∧
      ∀ n, Works (4*p-1) n c := by
  let P := -powerSum (oddQuadratic p)
  have hP : P = 1+3^(2*p-2)-3^(2*p-1)+3^(2*p)+3^(4*p+2) := by
    simp [P, oddQuadratic, powerSum, value]
    ring
  refine ⟨8*P, ?_, fun n => ?_⟩
  · rw [hP, show 2*p-1-1 = 2*p-2 by omega]
    have h₁ := pow_vanish (m := 2*p-1) (i := 2*p-1) le_rfl
    have h₂ := pow_vanish (m := 2*p-1) (i := 2*p) (by omega)
    have h₃ := pow_vanish (m := 2*p-1) (i := 4*p+2) (by omega)
    simpa using ((((h₁.sub_left (1+3^(2*p-2))).add h₂).add h₃).mul_left 8)
  · have hm : total (oddFixed p++oddQuadratic p++oddLinear p) = 0 := by
      norm_num [total, value, oddFixed, oddQuadratic, oddLinear]
    exact ⟨-value (oddFixed p++oddQuadratic p++oddLinear p) aa,
      4*P-powerSum (oddLinear p), fun j hj => clean_row_of_groups hm (odd_columns hp hj)⟩

/-- One coefficient in the displayed residue class works at every width. -/
theorem all_width_family_residue {L : ℕ} (hL : 3 ≤ L) :
    ∃ c : ℤ, c ≡ 8*(1+3^(L-1)) [ZMOD (3:ℤ)^L] ∧ ∀ n, Works (2*L+L%2) n c := by
  by_cases h : L%2 = 0
  · have hb := even_family (p := L/2) (by omega)
    simpa only [show 2*(L/2) = L by omega, show 4*(L/2) = 2*L+L%2 by omega] using hb
  · have hb := odd_family (p := (L+1)/2) (by omega)
    simpa only [show 2*((L+1)/2)-1 = L by omega,
      show 4*((L+1)/2)-1 = 2*L+L%2 by omega] using hb

/-- At last row `2*L + L%2`, one fixed coefficient works at every width
and its residue modulo `3^L` fails the parity sign rule. -/
theorem all_width_family {L : ℕ} (hL : 3 ≤ L) :
    ∃ c : ℤ, (∀ n, Works (2*L+L%2) n c) ∧ ¬ Admissible L c := by
  obtain ⟨c, hc, hw⟩ := all_width_family_residue hL
  refine ⟨c, hw, ?_⟩
  rintro ⟨q, hq, hs⟩
  exact sharp_family_not_admissible hL ⟨q, hq.trans hc, hs⟩

end Erdos406Runs.Intervals.Long
