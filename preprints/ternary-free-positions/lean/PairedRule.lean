module

public import CarryWords
public import SignRule

@[expose] public section

/-! For paired coefficients, the sign rule holds precisely for at most one true bit. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired.Balanced

/-- Division by a ternary pair whose digits are already balanced. -/
private lemma drop_pair (a b q : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (i : ℕ) : sdigit (a + 3 * (b + 3 * q)) (i + 2) = sdigit q i := by
  change low (tail (next (next (a + 3 * (b + 3 * q)))) i) = sdigit q i
  rw [next_add, next_of_signed ha, zero_add, next_add, next_of_signed hb, zero_add]
  rfl

private lemma digit_add_zero_pair (q : ℤ) (i : ℕ) :
    sdigit (9 * q) (i + 2) = sdigit q i := by
  rw [show 9 * q = 0 + 3 * (0 + 3 * q) by ring]
  exact drop_pair 0 0 q (by decide) (by decide) i

private lemma digit_add_neg_pair (q : ℤ) (i : ℕ) :
    sdigit (-4 + 9 * q) (i + 2) = sdigit q i := by
  rw [show -4 + 9 * q = -1 + 3 * (-1 + 3 * q) by ring]
  exact drop_pair (-1) (-1) q (by decide) (by decide) i

private lemma digit_zero_neg_pair (q : ℤ) : sdigit (-4 + 9 * q) 0 = -1 := by
  rw [show -4 + 9 * q = -1 + 3 * (-1 + 3 * q) by ring, sdigit, tail, low_add]
  rfl

private lemma digit_zero_pos_pair (q : ℤ) : sdigit (1 + 9 * q) 0 = 1 := by
  rw [show 1 + 9 * q = 1 + 3 * (3 * q) by ring, sdigit, tail, low_add]
  rfl

private lemma coeff_false (w : List Bool) : coefficient (false :: w) = 9 * coefficient w := by
  simp [coefficient]

private lemma coeff_true (w : List Bool) : coefficient (true :: w) = 8 + 9 * coefficient w := by
  simp [coefficient]

private lemma pair_modulus (w : List Bool) : (3 : ℤ) ^ (2 * w.length) = 9 ^ w.length := by
  rw [pow_mul]
  norm_num

/-- A pending carry of one in half the binary coefficient reaches a true bit as a positive digit. -/
private lemma pending_positive (w : List Bool) (q k : ℤ)
    (he : 16 * q = coefficient w + 8 + 9 ^ w.length * k) (hw : 0 < w.count true) :
    ∃ i < 2 * w.length, i % 2 = 0 ∧ sdigit q i = 1 := by
  induction w generalizing q with
  | nil => simp at hw
  | cons b w ih =>
    simp only [List.length_cons, pow_succ] at he
    have scale : (9 : ℤ) ^ w.length * 9 * k = 9 * (9 ^ w.length * k) := by ring
    rw [scale] at he
    cases b
    · rw [coeff_false] at he
      let q' := (q + 4) / 9
      have hq : q = -4 + 9 * q' := by dsimp [q']; omega
      have ht : 16 * q' = coefficient w + 8 + 9 ^ w.length * k := by omega
      obtain ⟨i, hi, hp, hd⟩ := ih q' ht (by simpa [List.count_cons] using hw)
      refine ⟨i + 2, by simp only [List.length_cons]; omega, by omega, ?_⟩
      rwa [hq, digit_add_neg_pair]
    · rw [coeff_true] at he
      let q' := (q - 1) / 9
      have hq : q = 1 + 9 * q' := by dsimp [q']; omega
      refine ⟨0, by simp, rfl, ?_⟩
      rw [hq, digit_zero_pos_pair]

private lemma count_of_encoded (w : List Bool) (q k : ℤ)
    (he : 16 * q = coefficient w + 9 ^ w.length * k)
    (hs : SignRule (2 * w.length) q) : w.count true ≤ 1 := by
  induction w generalizing q with
  | nil => simp
  | cons b w ih =>
    simp only [List.length_cons, pow_succ] at he
    have scale : (9 : ℤ) ^ w.length * 9 * k = 9 * (9 ^ w.length * k) := by ring
    rw [scale] at he
    cases b
    · rw [coeff_false] at he
      let q' := q / 9
      have hq : q = 9 * q' := by dsimp [q']; omega
      have ht : 16 * q' = coefficient w + 9 ^ w.length * k := by omega
      have hs' : SignRule (2 * w.length) q' := by
        intro i hi j hj hp
        have h := hs (i + 2) (by simp only [List.length_cons]; omega)
          (j + 2) (by simp only [List.length_cons]; omega) (by omega)
        rwa [hq, digit_add_zero_pair, digit_add_zero_pair] at h
      simpa [List.count_cons] using ih q' ht hs'
    · rw [coeff_true] at he
      let q' := (q + 4) / 9
      have hq : q = -4 + 9 * q' := by dsimp [q']; omega
      have ht : 16 * q' = coefficient w + 8 + 9 ^ w.length * k := by omega
      by_contra hn
      have hc : (true :: w).count true = w.count true + 1 := by simp
      have hw : 0 < w.count true := by omega
      obtain ⟨i, hi, hp, hd⟩ := pending_positive w q' k ht hw
      have h := hs 0 (by simp) (i + 2) (by simp only [List.length_cons]; omega) (by omega)
      rw [hq, digit_zero_neg_pair, digit_add_neg_pair, hd] at h
      norm_num at h

/-- The sign rule at the width of the coefficient already forces at most one true bit. -/
theorem count_true_le_one_of_paired_sign_rule {w : List Bool} {q : ℤ}
    (he : 16 * q ≡ coefficient w [ZMOD (3 : ℤ) ^ (2 * w.length)])
    (hs : SignRule (2 * w.length) q) : w.count true ≤ 1 := by
  rw [pair_modulus] at he
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp he
  exact count_of_encoded w q (-k) (by rw [mul_neg]; omega) hs

private lemma coeff_of_count_zero {w : List Bool} (h : w.count true = 0) : coefficient w = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [coeff_false, ih (by simpa [List.count_cons] using h), mul_zero]
    · simp at h

private lemma coeff_of_count_one {w : List Bool} (h : w.count true = 1) :
    ∃ i : ℕ, coefficient w = 8 * (3 : ℤ) ^ (2 * i) := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b
    · obtain ⟨i, hi⟩ := ih (by simpa [List.count_cons] using h)
      refine ⟨i + 1, ?_⟩
      rw [coeff_false, hi, show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]
      ring
    · have hw : w.count true = 0 := by simpa [List.count_cons] using h
      refine ⟨0, ?_⟩
      rw [coeff_true, coeff_of_count_zero hw]
      norm_num

private lemma twice_pack_neg_ones (n : ℕ) :
    2 * pack n (fun _ => -1) = 1 - (3 : ℤ)^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pow_succ]
    change 2 * (-1 + 3 * pack n (fun _ => -1)) = _
    linarith only [ih]

private lemma sign_rule_of_nonpos {n : ℕ} {q : ℤ}
    (h : ∀ i < n, sdigit q i ≤ 0) : SignRule n q := by
  intro i hi j hj _
  have := mul_nonneg_of_nonpos_of_nonpos (h i hi) (h j hj)
  omega

/-- A paired word passes the sign rule at every width exactly when it has at most one true bit. -/
theorem paired_sign_rule_iff_count_true_le_one (w : List Bool) :
    (∀ n : ℕ, ∃ q : ℤ, 16 * q ≡ coefficient w [ZMOD (3 : ℤ)^n] ∧ SignRule n q) ↔
      w.count true ≤ 1 := by
  constructor
  · intro h
    obtain ⟨q, he, hs⟩ := h (2 * w.length)
    exact count_true_le_one_of_paired_sign_rule he hs
  · intro hw n
    by_cases h0 : w.count true = 0
    · refine ⟨0, by rw [coeff_of_count_zero h0, mul_zero], sign_rule_of_nonpos ?_⟩
      intro i hi
      have e (j : ℕ) : tail 0 j = 0 := by
        induction j with
        | zero => rfl
        | succ j ih => rw [tail_succ, ih]; rfl
      rw [sdigit, e]
      decide
    · obtain ⟨i, hi⟩ := coeff_of_count_one (by omega : w.count true = 1)
      let q := (3 : ℤ) ^ (2 * i) * pack n (fun _ => -1)
      refine ⟨q, ?_, sign_rule_of_nonpos ?_⟩
      · apply Int.modEq_of_dvd
        refine ⟨8 * (3 : ℤ) ^ (2 * i), ?_⟩
        rw [hi]
        dsimp [q]
        calc
          8 * (3 : ℤ) ^ (2 * i) - 16 * (3 ^ (2 * i) * pack n (fun _ => -1)) =
              8 * 3 ^ (2 * i) * (1 - 2 * pack n (fun _ => -1)) := by ring
          _ = _ := by rw [twice_pack_neg_ones]; ring
      · intro j hj
        dsimp [q]
        rw [sdigit_shift]
        split
        · rw [sdigit_pack (fun _ _ => by decide) (by omega : j - 2 * i < n)]
          decide
        · exact le_rfl

#print axioms count_true_le_one_of_paired_sign_rule
#print axioms paired_sign_rule_iff_count_true_le_one

end Erdos406Runs.Intervals.Paired.Balanced
