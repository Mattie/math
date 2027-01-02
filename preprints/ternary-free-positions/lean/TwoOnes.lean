module

public import SharpFamily

@[expose] public section

/-! Four ordered ternary runs give one witness for all rows below a cutoff. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Erdos406Runs.Witness

private def w (a b k : ℕ) : ℤ := aa (2*b+1) - aa k + aa (2*a+1) - aa b
private def y (a b k : ℕ) : ℤ := 4 + 3^(a+1) - 3^b - 3^k

private def row (a b k j : ℕ) : ℤ :=
  Pattern (w a b k) (y a b k) (8*(1+3^a)) j

private lemma double_row (a b k j : ℕ) :
    2 * row a b k j = (3 : ℤ)^(2*a+1) + 3^(2*b+1) + 3^(2*j) + 3^(2*j+a) -
      1 - 3^(j+a) - 3^(j+b) - 3^(j+k) := by
  have expand_double (w y p : ℤ) :
      2 * Pattern w y (8*p) j =
        2*w + (3^j-1)*(y-4*p) + (3^j*3^j-1)*p := by
    rw [Pattern, ← two j]
    linear_combination 4*p * four j
  rw [row, w, y, expand_double, two_mul j, pow_add _ (j+j) a, pow_add _ j j,
    pow_add _ j a, pow_add _ j b, pow_add _ j k, pow_succ _ a,
    ← two (2*b+1), ← two k, ← two (2*a+1), ← two b]
  ring

private lemma extend_by_ones {n lo hi : ℕ} {x : ℤ}
    (hx : Word n x) (hn : n ≤ lo) (hh : lo ≤ hi) :
    ∃ z, Word hi z ∧ 2*z = 2*x + (3 : ℤ)^hi - 3^lo := by
  refine ⟨x + 3^lo * aa (hi-lo), ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le hh] using (hx.pad hn).join (ones_word (two (hi-lo)))
  · rw [show (3 : ℤ)^hi = 3^lo * 3^(hi-lo) by rw [← pow_add, Nat.add_sub_of_le hh]]
    linear_combination (3 : ℤ)^lo * two (hi-lo)

private lemma word_of_four_runs {z : ℤ} {a b c d e f g h : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hef : e ≤ f) (hfg : f ≤ g) (hgh : g ≤ h)
    (hz : 2*z = (3 : ℤ)^b - 3^a + (3^d - 3^c) + (3^f - 3^e) + (3^h - 3^g)) :
    Word h z := by
  obtain ⟨u, hu, eu⟩ := extend_by_ones (Word.zero 0) (Nat.zero_le a) hab
  obtain ⟨v, hv, ev⟩ := extend_by_ones hu hbc hcd
  obtain ⟨w, hw, ew⟩ := extend_by_ones hv hde hef
  obtain ⟨x, hx, ex⟩ := extend_by_ones hw hfg hgh
  rwa [show z = x by omega]

private lemma word_of_ordered_endpoints {a b k j p q r s : ℕ}
    (h₀ : p ≤ j+a) (h₁ : j+a ≤ q) (h₂ : q ≤ j+b)
    (h₃ : j+b ≤ r) (h₄ : r ≤ j+k) (h₅ : j+k ≤ s)
    (he : (3 : ℤ)^p + 3^q + 3^r + 3^s = 3^(2*a+1) + 3^(2*b+1) + 3^(2*j) + 3^(2*j+a)) :
    Word s (row a b k j) := by
  apply word_of_four_runs (a := 0) (b := p) (c := j+a) (d := q) (e := j+b)
    (f := r) (g := j+k) (Nat.zero_le p) h₀ h₁ h₂ h₃ h₄ h₅
  rw [double_row, pow_zero]
  linarith only [he]

private lemma full_row_word {L a b k j : ℕ} (hL : 3 ≤ L)
    (ha : a = L-1) (hb : b = a+(L+1)/2) (hk : k = 2*L+L%2-1) (hj : j ≤ k) :
    ∃ m, Word m (row a b k j) := by
  by_cases h₁ : j ≤ L/2
  · exact ⟨_, word_of_ordered_endpoints (p := 2*j) (q := 2*j+a) (r := 2*a+1)
      (s := 2*b+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)⟩
  by_cases h₂ : j ≤ a
  · exact ⟨_, word_of_ordered_endpoints (p := 2*j) (q := 2*a+1) (r := 2*j+a)
      (s := 2*b+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)⟩
  by_cases h₃ : j ≤ L
  · exact ⟨_, word_of_ordered_endpoints (p := 2*a+1) (q := 2*j) (r := 2*j+a)
      (s := 2*b+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)⟩
  by_cases h₄ : j ≤ b
  · exact ⟨_, word_of_ordered_endpoints (p := 2*a+1) (q := 2*j) (r := 2*b+1)
      (s := 2*j+a) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)⟩
  · exact ⟨_, word_of_ordered_endpoints (p := 2*a+1) (q := 2*b+1) (r := 2*j)
      (s := 2*j+a) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by ring)⟩

private lemma cancel_double_mod {n : ℕ} {x y : ℤ}
    (h : 2*x ≡ 2*y [ZMOD (3 : ℤ)^n]) : x ≡ y [ZMOD (3 : ℤ)^n] := by
  obtain ⟨k, hk⟩ := h.dvd
  refine Int.modEq_of_dvd ⟨(y-x)-aa n*k, ?_⟩
  have e : 2*(y-x) = 3^n*k := by linarith only [hk]
  linear_combination (y-x)*two n - aa n*e

private lemma extra_row_clean {L a b k : ℕ} (hL : 3 ≤ L)
    (ha : a = L-1) (hb : b = a+(L+1)/2) (hk : k = 2*L+L%2-1) :
    CleanTo (2*k+1) (row a b k (k+1)) := by
  let n := 2*k+1
  let s := k+1+b
  obtain ⟨x, hx, ex⟩ := extend_by_ones (Word.zero 0) (Nat.zero_le 0) (Nat.zero_le (2*a+1))
  obtain ⟨y, hy, ey⟩ := extend_by_ones hx (by dsimp [s]; omega : 2*a+1 ≤ s)
    (by dsimp [s,n]; omega : s ≤ n)
  refine clean_congr (of_word hy n) (cancel_double_mod ?_)
  apply Int.modEq_of_dvd
  refine ⟨1 + 3^(a+1), ?_⟩
  rw [double_row, ey, ex, pow_zero]
  have e₀ : 2*(k+1) = n+1 := by dsimp [n]; omega
  have e₁ : 2*(k+1)+a = n+(a+1) := by dsimp [n]; omega
  have e₂ : k+1+a = 2*b+1 := by omega
  have e₃ : k+1+b = s := rfl
  have e₄ : k+1+k = n := by dsimp [n]; omega
  rw [e₁, e₀, e₂, e₃, e₄, pow_add _ n (a+1), pow_succ _ n]
  ring

/-- All rows with index below `2*L+L%2` are clean nonnegative integers. -/
theorem four_run_integer_rows {L j : ℕ} (hL : 3 ≤ L) (hj : j < 2*L+L%2) :
    let a := L-1
    let b := a+(L+1)/2
    let k := 2*L+L%2-1
    ∃ m, Word m
      (Pattern (aa (2*b+1) - aa k + aa (2*a+1) - aa b)
        (4 + 3^(a+1) - 3^b - 3^k) (8*(1+3^a)) j) := by
  intro a b k
  exact full_row_word hL rfl rfl rfl (by dsimp [k]; omega)

/-- The same rows certify `Works` at every width below the row-count cutoff. -/
theorem four_run_works_at_every_width {L : ℕ} (hL : 3 ≤ L) (n : ℕ) :
    Works (2*L+L%2-1) n (8*(1+(3 : ℤ)^(L-1))) := by
  let a := L-1
  let b := a+(L+1)/2
  let k := 2*L+L%2-1
  refine ⟨w a b k, y a b k, fun j hj => ?_⟩
  obtain ⟨m, hw⟩ := four_run_integer_rows hL (j := j) (by omega)
  exact of_word hw n

/-- The next row also stays clean modulo `3^n` for `n ≤ 2*(2*L+L%2)-1`. -/
theorem four_run_works_one_more {L n : ℕ} (hL : 3 ≤ L) (hn : n ≤ 2*(2*L+L%2)-1) :
    Works (2*L+L%2) n (8*(1+(3 : ℤ)^(L-1))) := by
  let a := L-1
  let b := a+(L+1)/2
  let k := 2*L+L%2-1
  refine ⟨w a b k, y a b k, fun j hj => ?_⟩
  by_cases h : j ≤ k
  · obtain ⟨m, hw⟩ := four_run_integer_rows hL (j := j) (by dsimp [k] at h; omega)
    exact of_word hw n
  · have e : j = k+1 := by dsimp [k] at h ⊢; omega
    subst j
    exact shorten (extra_row_clean hL rfl rfl (show k = 2*L+L%2-1 from rfl))
      (by dsimp [k]; omega)

/-- Every member of the four-run witness family violates the sign rule at width `L`. -/
theorem four_run_counterexample {L : ℕ} (hL : 3 ≤ L) :
    (∀ n, Works (2*L+L%2-1) n (8*(1+(3 : ℤ)^(L-1)))) ∧
    (∀ n ≤ 2*(2*L+L%2)-1, Works (2*L+L%2) n (8*(1+(3 : ℤ)^(L-1)))) ∧
    ¬ Admissible L (8*(1+(3 : ℤ)^(L-1))) :=
  ⟨four_run_works_at_every_width hL, fun _ hn => four_run_works_one_more hL hn,
    sharp_family_not_admissible hL⟩

private lemma odd_parameters (d : ℕ) :
    (2*d+1)-1 = 2*d ∧ 2*d+(2*d+1+1)/2 = 3*d+1 ∧
      2*(2*d+1)+(2*d+1)%2 = 4*d+3 := by omega

theorem two_ones_works_at_every_width {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Works (4*d+2) n (8*(1+(9 : ℤ)^d)) := by
  have e : (9 : ℤ)^d = 3^(2*d) := by rw [pow_mul]; norm_num
  have h := four_run_works_at_every_width (L := 2*d+1) (by omega) n
  rw [(odd_parameters d).1, (odd_parameters d).2.2, ← e,
    show 4*d+3-1 = 4*d+2 by omega] at h
  exact h

theorem two_ones_works_one_more {d n : ℕ} (hd : 0 < d) (hn : n ≤ 8*d+5) :
    Works (4*d+3) n (8*(1+(9 : ℤ)^d)) := by
  have e : (9 : ℤ)^d = 3^(2*d) := by rw [pow_mul]; norm_num
  have h := four_run_works_one_more (L := 2*d+1) (n := n) (by omega) (by omega)
  rwa [(odd_parameters d).1, (odd_parameters d).2.2, ← e] at h

#print axioms four_run_integer_rows
#print axioms four_run_counterexample
#print axioms two_ones_works_at_every_width
#print axioms two_ones_works_one_more

end Erdos406Runs.Intervals.Long
