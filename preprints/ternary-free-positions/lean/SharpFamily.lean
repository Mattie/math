module

public import Projection

@[expose] public section

/-! Uniform lower-bound witnesses at width `2⌈3L/2⌉-1`. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Erdos406Runs.Witness Paired.Balanced

private lemma cancel_double {m : ℕ} {x y : ℤ}
    (h : 2*x ≡ 2*y [ZMOD (3 : ℤ)^m]) :
    x ≡ y [ZMOD (3 : ℤ)^m] := by
  obtain ⟨k, hk⟩ := h.dvd
  refine Int.modEq_of_dvd ⟨(y-x)-aa m*k, ?_⟩
  have e : 2*(y-x) = 3^m*k := by linarith only [hk]
  linear_combination (y-x)*two m - aa m*e

/-- Append ones in positions `[lo, hi)`, with zeros between them and the original word. -/
private lemma append_run {n lo hi : ℕ} {x : ℤ}
    (hx : Word n x) (hn : n ≤ lo) (hlo : lo ≤ hi) :
    ∃ z, Word hi z ∧ 2*z = 2*x + (3 : ℤ)^hi - 3^lo := by
  refine ⟨x + 3^lo * aa (hi-lo), ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le hlo] using (hx.pad hn).join (ones_word (two (hi-lo)))
  · have e : (3 : ℤ)^hi = 3^lo * 3^(hi-lo) := by rw [← pow_add, Nat.add_sub_of_le hlo]
    rw [e]
    linear_combination (3 : ℤ)^lo * two (hi-lo)

private lemma clean_of_three_runs {n : ℕ} {z : ℤ} {a b c d e f : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f)
    (h : (3 : ℤ)^b - 3^a + (3^d - 3^c) + (3^f - 3^e) ≡ 2*z [ZMOD (3 : ℤ)^n]) :
    CleanTo n z := by
  obtain ⟨u, hu, eu⟩ := append_run (Word.zero 0) (Nat.zero_le a) hab
  obtain ⟨v, hv, ev⟩ := append_run hu hbc hcd
  obtain ⟨w, hw, ew⟩ := append_run hv hde hef
  have e : 2*w = (3 : ℤ)^b - 3^a + (3^d - 3^c) + (3^f - 3^e) := by omega
  rw [← e] at h
  exact clean_congr (of_word hw n) (cancel_double h)

private lemma pow_zero_mod {n i : ℕ} (hi : n ≤ i) :
    (3 : ℤ)^i ≡ 0 [ZMOD (3 : ℤ)^n] := by
  apply Int.modEq_of_dvd
  simpa using dvd_neg.mpr (pow_dvd_pow (3 : ℤ) hi)

private lemma double_witness_row (a b j : ℕ) :
    2 * Pattern (aa (2*a+1) - aa b) (4 + 3^(a+1) - 3^b) (8 * (1 + 3^a)) j =
      (3 : ℤ)^(2*a+1) - 1 + 3^(2*j) + 3^(2*j+a) - 3^(j+a) - 3^(j+b) := by
  have expand_double (w y p : ℤ) :
      2 * Pattern w y (8*p) j =
        2*w + (3^j-1)*(y-4*p) + (3^j*3^j-1)*p := by
    rw [Pattern, ← two j]
    linear_combination 4*p * four j
  rw [expand_double, two_mul j, pow_add _ (j+j) a, pow_add _ j j,
    pow_add _ j a, pow_add _ j b, pow_succ _ a, ← two (2*a+1), ← two b]
  ring

/-- At width one below the proposed diagonal cutoff, the explicit witness gives clean
rows for every row index. -/
theorem sharp_family_rows {L : ℕ} (hL : 3 ≤ L) :
    let a := L-1
    let b := (3*L+1)/2-1
    ∀ j : ℕ, CleanTo (2*b+1)
      (Pattern (aa (2*a+1) - aa b) (4 + 3^(a+1) - 3^b) (8*(1+3^a)) j) := by
  intro a b j
  let n := 2*b+1
  change CleanTo n (Pattern (aa (2*a+1) - aa b) (4 + 3^(a+1)-3^b) (8*(1+3^a)) j)
  have ha : a = L-1 := rfl
  have hb : b = a + (L+1)/2 := by dsimp [a,b]; omega
  have hn : n = 2*b+1 := rfl
  have hrow := double_witness_row a b j
  by_cases hja : j ≤ a
  · by_cases hj : j ≤ L/2
    · apply clean_of_three_runs (a := 0) (b := 2*j) (c := j+a) (d := 2*j+a)
          (e := j+b) (f := 2*a+1) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hrow, pow_zero]
      exact congrArg (fun x : ℤ => x % 3^n) (by ring)
    · apply clean_of_three_runs (a := 0) (b := 2*j) (c := j+a) (d := 2*a+1)
          (e := j+b) (f := 2*j+a) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hrow, pow_zero]
      exact congrArg (fun x : ℤ => x % 3^n) (by ring)
  · by_cases hjb : j ≤ b
    · apply clean_of_three_runs (a := 0) (b := 2*a+1) (c := j+a) (d := 2*j)
          (e := j+b) (f := 2*j+a) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hrow, pow_zero]
      exact congrArg (fun x : ℤ => x % 3^n) (by ring)
    · let s := min (j+a) n
      have hs₀ : 2*a+1 ≤ s := by dsimp [s]; omega
      have hs₁ : s ≤ n := min_le_right _ _
      apply clean_of_three_runs (a := 0) (b := 2*a+1) (c := s) (d := n)
          (e := n) (f := n) (by omega) hs₀ hs₁ le_rfl le_rfl
      rw [hrow, pow_zero, sub_self, add_zero]
      have hpow : (3 : ℤ)^s ≡ 3^(j+a) [ZMOD (3 : ℤ)^n] := by
        by_cases hs : j+a ≤ n
        · rw [show s = j+a from min_eq_left hs]
        · rw [show s = n from min_eq_right (by omega)]
          exact (pow_zero_mod le_rfl).trans (pow_zero_mod (by omega)).symm
      have hleft := ((pow_zero_mod (n := n) (i := n) le_rfl).sub hpow).add_left
        ((3 : ℤ)^(2*a+1)-1)
      have hright : (3 : ℤ)^(2*a+1)-1 + 0 - 3^(j+a) ≡
          3^(2*a+1)-1 + 3^(2*j)+3^(2*j+a)-3^(j+a)-3^(j+b) [ZMOD (3 : ℤ)^n] := by
        have h₀ := (pow_zero_mod (n := n) (i := 2*j) (by omega)).symm
        have h₁ := (pow_zero_mod (n := n) (i := 2*j+a) (by omega)).symm
        have h₂ := (pow_zero_mod (n := n) (i := j+b) (by omega)).symm
        have h := (((h₀.add_left ((3 : ℤ)^(2*a+1)-1)).add h₁).sub_right (3^(j+a))).sub h₂
        simpa using h
      exact hleft.trans (by simpa [sub_eq_add_neg] using hright)

theorem sharp_family_works {L : ℕ} (hL : 3 ≤ L) (J : ℕ) :
    Works J (2 * ((3*L+1)/2-1) + 1) (8*(1+(3 : ℤ)^(L-1))) :=
  ⟨_, _, fun j _ => sharp_family_rows hL j⟩

/-- The first `a` balanced digits are negative and the next is positive. -/
private def neg_then_pos : ℕ → ℤ
  | 0 => 1
  | a+1 => -1 + 3 * neg_then_pos a

private lemma two_neg_then_pos (a : ℕ) : 2 * neg_then_pos a = 1 + (3 : ℤ)^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [neg_then_pos, pow_succ]; omega

private lemma sdigit_neg_then_pos (a i : ℕ) (hi : i ≤ a) :
    sdigit (neg_then_pos a) i = if i = a then 1 else -1 := by
  induction a generalizing i with
  | zero =>
    have e : i = 0 := by omega
    subst i
    decide
  | succ a ih =>
    cases i with
    | zero => simp [neg_then_pos, sdigit, tail, low]
    | succ i =>
      rw [neg_then_pos, sdigit, tail, next_add, show next (-1) = 0 by decide, zero_add]
      simpa only [sdigit, Nat.succ_inj] using ih i (by omega)

theorem sharp_family_not_admissible {L : ℕ} (hL : 3 ≤ L) :
    ¬ Admissible L (8*(1+(3 : ℤ)^(L-1))) := by
  rintro ⟨q, hq, hs⟩
  let a := L-1
  have he : 16 * neg_then_pos a = 8*(1+(3 : ℤ)^(L-1)) := by
    have h := two_neg_then_pos (L-1)
    change 16 * neg_then_pos (L-1) = _
    linarith only [h]
  rw [← he] at hq
  have scale (z : ℤ) : 16*z = 2*(2*(2*(2*z))) := by ring
  rw [scale q, scale (neg_then_pos a)] at hq
  have hmod := cancel_double (cancel_double (cancel_double (cancel_double hq)))
  have hbad := hs (a-2) (by dsimp [a]; omega) a (by dsimp [a]; omega)
    (by dsimp [a]; omega)
  rw [sdigit_equiv hmod (by dsimp [a]; omega), sdigit_equiv hmod (by dsimp [a]; omega),
    sdigit_neg_then_pos _ _ (by omega), sdigit_neg_then_pos _ _ le_rfl] at hbad
  simp [show a-2 ≠ a by dsimp [a]; omega] at hbad

/-- At `J = n = 2⌈3L/2⌉-1` there is a working class that fails the sign rule at width `L`. -/
theorem diagonal_sharp_family {L : ℕ} (hL : 3 ≤ L) :
    let b := (3*L+1)/2-1
    Works (2*b+1) (2*b+1) (8*(1+(3 : ℤ)^(L-1))) ∧
      ¬ Admissible L (8*(1+(3 : ℤ)^(L-1))) :=
  ⟨sharp_family_works hL _, sharp_family_not_admissible hL⟩

#print axioms sharp_family_rows
#print axioms sharp_family_works
#print axioms sharp_family_not_admissible
#print axioms diagonal_sharp_family

end Erdos406Runs.Intervals.Long
