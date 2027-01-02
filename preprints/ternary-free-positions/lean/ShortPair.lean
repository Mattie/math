module

public import PairedRule
public import Projection

@[expose] public section

/-! Detecting a second paired one needs only the even digit of its pair. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired.Balanced
open Erdos406Runs.Intervals.Long

private lemma peel_pair {n : ℕ} {q s p : ℤ}
    (h : 16*q ≡ 16*s+9*p [ZMOD (3 : ℤ)^(n+2)]) :
    ∃ z, q = s+9*z ∧ 16*z ≡ p [ZMOD (3 : ℤ)^n] := by
  obtain ⟨k, hk⟩ := h.dvd
  rw [pow_add, show (3 : ℤ)^2 = 9 by decide, mul_comm (3^n) 9, mul_assoc] at hk
  let z := (q-s)/9
  have hz : q = s+9*z := by dsimp [z]; omega
  exact ⟨z, hz, Int.modEq_of_dvd ⟨k, by omega⟩⟩

private lemma after_pair (s z : ℤ) (hs : s = 0 ∨ s = -4) (i : ℕ) :
    sdigit (s+9*z) (i+2) = sdigit z i := by
  rcases hs with rfl | rfl
  · rw [show 0+9*z = (3 : ℤ)^2*z by norm_num, sdigit_shift,
      ite_eq_left (show 2 ≤ i+2 by omega), Nat.add_sub_cancel]
  · rw [show -4+9*z = -1+3*(-1+3*z) by ring]
    change low (tail (next (next (-1+3*(-1+3*z)))) i) = sdigit z i
    simp only [next_add, show next (-1) = 0 by decide, zero_add, sdigit]

private lemma peel_width (w : List Bool) (b : Bool) (hw : 0 < w.length) :
    2*(b::w).length-1 = (2*w.length-1)+2 := by
  simp only [List.length_cons]
  omega

private lemma positive_with_pending {w : List Bool} {q : ℤ}
    (he : 16*q ≡ coefficient w+8 [ZMOD (3 : ℤ)^(2*w.length-1)])
    (hw : 0 < w.count true) :
    ∃ i < 2*w.length-1, i % 2 = 0 ∧ sdigit q i = 1 := by
  induction w generalizing q with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · have ht : 0 < w.count true := by simpa using hw
      have hl : 0 < w.length := by
        cases w with
        | nil => simp at ht
        | cons b w => simp
      rw [peel_width w false hl, show coefficient (false::w)+8 =
        16*(-4)+9*(coefficient w+8) by simp [coefficient]; ring] at he
      obtain ⟨z, hz, hm⟩ := peel_pair he
      obtain ⟨i, hi, hp, hd⟩ := ih hm ht
      refine ⟨i+2, by rw [peel_width w false hl]; omega, by omega, ?_⟩
      rwa [hz, after_pair _ _ (Or.inr rfl)]
    · have hl : 0 < 2*(true::w).length-1 := by simp only [List.length_cons]; omega
      have hm := he.of_dvd (pow_dvd_pow (3 : ℤ) (show 1 ≤ 2*(true::w).length-1 by omega))
      rw [pow_one, show coefficient (true::w)+8 = 16 + 9*coefficient w by
        simp [coefficient]; ring] at hm
      obtain ⟨k, hk⟩ := hm.dvd
      refine ⟨0, hl, rfl, ?_⟩
      rw [sdigit, tail, low]
      omega

/-- At the width ending at the first digit of the final pair, at most one true bit is possible. -/
theorem count_true_le_one_of_short_paired_sign_rule {w : List Bool} {q : ℤ}
    (he : 16*q ≡ coefficient w [ZMOD (3 : ℤ)^(2*w.length-1)])
    (hs : SignRule (2*w.length-1) q) : w.count true ≤ 1 := by
  induction w generalizing q with
  | nil => simp
  | cons b w ih =>
    by_cases hl : 0 < w.length
    · rw [peel_width w b hl] at he hs
      cases b
      · rw [show coefficient (false::w) = 16*0+9*coefficient w by simp [coefficient]] at he
        obtain ⟨z, hz, hm⟩ := peel_pair he
        have ha : SignRule (2*w.length-1) z := by
          intro i hi j hj hp
          have h := hs (i+2) (by omega) (j+2) (by omega) (by omega)
          rwa [hz, after_pair _ _ (Or.inl rfl), after_pair _ _ (Or.inl rfl)] at h
        simpa using ih hm ha
      · by_contra! hn
        have hc : (true::w).count true = w.count true+1 := by simp
        have ht : 0 < w.count true := by omega
        rw [show coefficient (true::w) = 16*(-4)+9*(coefficient w+8) by
          simp [coefficient]; ring] at he
        obtain ⟨z, hz, hm⟩ := peel_pair he
        obtain ⟨i, hi, hp, hd⟩ := positive_with_pending hm ht
        have hlow : sdigit q 0 = -1 := by rw [hz, sdigit, tail, low]; omega
        have h := hs 0 (by omega) (i+2) (by omega) (by omega)
        rw [hlow, hz, after_pair _ _ (Or.inr rfl), hd] at h
        norm_num at h
    · have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w
      cases b <;> decide

private lemma coefficient_take_mod (w : List Bool) (m : ℕ) :
    coefficient w ≡ coefficient (w.take m) [ZMOD (3 : ℤ)^(2*m)] := by
  induction m generalizing w with
  | zero => simp [Int.ModEq]
  | succ m ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have h := (ih w).mul_left' (c := 9)
      rw [show 9 * (3 : ℤ)^(2*m) = 3^(2*(m+1)) by
        rw [show 2*(m+1) = 2+2*m by omega, pow_add]; norm_num] at h
      simpa only [List.take_succ_cons, coefficient] using h.add_left (8*(b.toNat : ℤ))

/-- A coefficient passing the sign rule through the even digit of pair `m-1` has
at most one true bit among its first `m` letters. -/
theorem count_true_le_one_of_take_admissible {w : List Bool} {m : ℕ}
    (h : Admissible (2*m-1) (coefficient w)) : (w.take m).count true ≤ 1 := by
  obtain ⟨q, he, hs⟩ := h
  have hn : 2*(w.take m).length-1 ≤ 2*m-1 := by simp only [List.length_take]; omega
  apply count_true_le_one_of_short_paired_sign_rule
    ((he.trans ((coefficient_take_mod w m).of_dvd (pow_dvd_pow _ (by omega)))).of_dvd (pow_dvd_pow _ hn))
  exact fun i hi j hj hp => hs i (by omega) j (by omega) hp

theorem count_true_le_one_of_short_paired_admissible {w : List Bool}
    (h : Admissible (2*w.length-1) (coefficient w)) : w.count true ≤ 1 := by
  simpa using count_true_le_one_of_take_admissible h

/-- At width `n`, exactly the paired letters whose even position is visible count
toward the sign-rule obstruction. -/
theorem paired_admissible_iff_count_take (w : List Bool) (n : ℕ) :
    Admissible n (coefficient w) ↔ (w.take ((n+1)/2)).count true ≤ 1 := by
  let m := (n+1)/2
  have lower : 2*m-1 ≤ n := by dsimp [m]; omega
  have upper : n ≤ 2*m := by dsimp [m]; omega
  constructor
  · rintro ⟨q, he, hs⟩
    exact count_true_le_one_of_take_admissible
      ⟨q, he.of_dvd (pow_dvd_pow _ lower), fun i hi j hj hp => hs i (by omega) j (by omega) hp⟩
  · intro h
    obtain ⟨q, he, hs⟩ := (paired_sign_rule_iff_count_true_le_one (w.take m)).mpr h n
    exact ⟨q, he.trans ((coefficient_take_mod w m).of_dvd (pow_dvd_pow _ upper)).symm, hs⟩

/-- Any two true bits force failure as soon as the second bit's even ternary position
is visible, regardless of the later letters. -/
theorem not_admissible_of_two_true_bits {w : List Bool} {i j : ℕ}
    (hij : i < j) (hj : j < w.length)
    (hi_true : w[i]'(by omega) = true) (hj_true : w[j] = true) :
    ¬ Admissible (2*j+1) (coefficient w) := by
  intro h
  have h' : Admissible (2*(j+1)-1) (coefficient w) := by
    rw [show 2*(j+1)-1 = 2*j+1 by omega]
    exact h
  have hc := count_true_le_one_of_take_admissible h'
  have hi : i < (w.take j).length := by rw [List.length_take]; omega
  have hm : true ∈ w.take j := by
    have hm := List.getElem_mem (l := w.take j) hi
    rwa [List.getElem_take, hi_true] at hm
  have hp := List.count_pos_iff.mpr hm
  rw [List.take_succ_eq_append_getElem hj, hj_true, List.count_append,
    show [true].count true = 1 by decide] at hc
  omega

#print axioms count_true_le_one_of_short_paired_sign_rule
#print axioms count_true_le_one_of_take_admissible
#print axioms count_true_le_one_of_short_paired_admissible
#print axioms paired_admissible_iff_count_take
#print axioms not_admissible_of_two_true_bits

end Erdos406Runs.Intervals.Paired.Balanced
