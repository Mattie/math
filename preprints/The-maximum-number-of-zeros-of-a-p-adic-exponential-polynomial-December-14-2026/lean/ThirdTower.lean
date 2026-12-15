module

public import TowerIndex
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-! # From gaps between nonzero digits to the third term -/

namespace Expo.Third

variable {p : ℕ}

private theorem tower_ge (hp : p.Prime) (n : ℕ) :
    n ≤ (fun x : ℕ => p ^ x)^[n] 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans_lt (Nat.lt_pow_self hp.one_lt)

private theorem star_le_self (hp : p.Prime) (n : ℕ) : star p n ≤ n :=
  Nat.sInf_le (s := {i : ℕ | n ≤ (fun x : ℕ => p ^ x)^[i] 1}) (tower_ge hp n)

private theorem tower_covers (hp : p.Prime) (n : ℕ) :
    n ≤ (fun x : ℕ => p ^ x)^[star p n] 1 :=
  Nat.sInf_mem (s := {i : ℕ | n ≤ (fun x : ℕ => p ^ x)^[i] 1}) ⟨n, tower_ge hp n⟩

private theorem star_mono (hp : p.Prime) {a b : ℕ} (h : a ≤ b) : star p a ≤ star p b :=
  Nat.sInf_le (s := {i : ℕ | a ≤ (fun x : ℕ => p ^ x)^[i] 1}) (h.trans (tower_covers hp b))

private theorem star_step (hp : p.Prime) {a b : ℕ} (h : a ≤ p ^ b) :
    star p a ≤ star p b + 1 := by
  apply Nat.sInf_le
  show a ≤ (fun x : ℕ => p ^ x)^[star p b + 1] 1
  rw [Function.iterate_succ_apply']
  exact h.trans (Nat.pow_le_pow_right hp.pos (tower_covers hp b))

private theorem twice_le_pow (hp : p.Prime) (n : ℕ) : 2 * n ≤ p ^ n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [pow_succ, Nat.mul_comm (p ^ k)]
    exact Nat.mul_le_mul hp.two_le (Nat.lt_pow_self hp.one_lt)

/-- Once above twice the step size, one tower level absorbs a step. -/
private theorem star_linear (hp : p.Prime) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    m * star p n ≤ n + m * (2 * m) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2 * m
    · exact (Nat.mul_le_mul_left m ((star_le_self hp n).trans hn)).trans (Nat.le_add_left _ _)
    have step := star_step hp (show n ≤ p ^ (n - m) from
      le_trans (by omega) (twice_le_pow hp (n - m)))
    have bound := Nat.mul_le_mul_left m step
    rw [Nat.mul_succ] at bound
    have := ih (n - m) (by omega)
    omega

/-- Truncating immediately below the highest occupied place loses a positive digit. -/
private theorem digit_drop (hp : p.Prime) {r x : ℕ} (hlo : p ^ r ≤ x)
    (hhi : x < p ^ (r + 1)) :
    (Nat.digits p (x % p ^ r)).sum + 1 ≤ (Nat.digits p x).sum := by
  have hpow : 0 < p ^ r := Nat.pow_pos hp.pos
  have hlen := (Nat.digits_length_le_iff hp.one_lt _).mpr (Nat.mod_lt x hpow)
  have hpos : 0 < x / p ^ r := Nat.div_pos hlo hpow
  have hlt : x / p ^ r < p := by
    rw [Nat.div_lt_iff_lt_mul hpow, Nat.mul_comm, ← pow_succ]
    exact hhi
  have h := Nat.digits_append_zeroes_append_digits (n := x % p ^ r)
    (k := r - (Nat.digits p (x % p ^ r)).length) hp.one_lt hpos
  rw [Nat.add_sub_of_le hlen, Nat.mod_add_div, Nat.digits_of_lt p _ hpos.ne' hlt] at h
  rw [← h, List.sum_append, List.sum_append, List.sum_singleton]
  omega

private theorem square_bound (hp : p.Prime) (A : ℕ) {x b : ℕ} (h : x ≤ p ^ b) :
    A * x ^ 2 ≤ p ^ (A + b * 2) := by
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.lt_pow_self hp.one_lt).le (Nat.pow_le_pow_left h 2)

/-- Rescale the argument quadratically so the gap bound costs exactly one tower level. -/
private theorem height_step (hp : p.Prime) {K x y W r : ℕ} (hhi : x < p ^ (r + 1))
    (hr : r ≤ K * (y + W + 2) ^ 2) :
    (4 * K + 8) * (x + W + 2) ^ 2 ≤ p ^ ((4 * K + 8) * (y + W + 2) ^ 2) := by
  have hs : x + W + 2 ≤ p ^ (r + 1 + (W + 2)) := by
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul (show x + 1 ≤ p ^ (r + 1) from hhi)
      (show W + 2 ≤ p ^ (W + 2) from (Nat.lt_pow_self hp.one_lt).le))
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega
  refine (square_bound hp _ hs).trans (Nat.pow_le_pow_right hp.pos ?_)
  have hw : W + 2 ≤ (y + W + 2) ^ 2 := by
    rw [pow_two]
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hk := Nat.mul_le_mul_left K (show 2 ≤ (y + W + 2) ^ 2 by omega)
  rw [Nat.add_mul (4 * K) 8, Nat.mul_assoc 4 K]
  omega

private theorem star_digits (hp : p.Prime) (K x W : ℕ)
    (hd : ∀ r : ℕ, x % (p ^ (r + 1)) ≥ p ^ r → r ≤ K * (x % (p ^ r) + W + 2) ^ 2) :
    star p ((4 * K + 8) * (x + W + 2) ^ 2) ≤
      (Nat.digits p x).sum + star p ((4 * K + 8) * (W + 2) ^ 2) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx]
    let r := Nat.log p x
    have hlo : p ^ r ≤ x := Nat.pow_log_le_self p hx
    have hhi : x < p ^ (r + 1) := Nat.lt_pow_succ_log_self hp.one_lt x
    have hy : x % p ^ r < p ^ r := Nat.mod_lt _ (Nat.pow_pos hp.pos)
    have hstep := star_step hp (height_step hp hhi (hd r (by rwa [Nat.mod_eq_of_lt hhi])))
    have hdrop := digit_drop hp hlo hhi
    have hrec : star p ((4 * K + 8) * (x % p ^ r + W + 2) ^ 2) ≤
        (Nat.digits p (x % p ^ r)).sum + star p ((4 * K + 8) * (W + 2) ^ 2) := by
      apply ih _ (hy.trans_le hlo)
      intro i hi
      have hir : i < r := by
        by_contra! h
        exact hy.not_ge ((Nat.pow_le_pow_right hp.pos h).trans (hi.trans (Nat.mod_le _ _)))
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hir)] at hi
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hir.le)]
      exact hd i hi
    omega

/-- Bounding each occupied digit position by the lower block and an allowance
`W` controls the iterated logarithm with the full coefficient on the digit sum. -/
theorem digit_tower {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (K : ℕ) :
    ∃ C : ℕ, ∀ x W : ℕ,
      (∀ r : ℕ, x % (p ^ (r + 1)) ≥ p ^ r → r ≤ K * (x % (p ^ r) + W + 2) ^ 2) →
      e * star p (x + 1) ≤ e * (Nat.digits p x).sum + W + C := by
  let A := 4 * K + 8
  refine ⟨A + 4 + (2 * e) * (2 * (2 * e)) + e, ?_⟩
  intro x W hd
  have hbase : e * star p (A * (W + 2) ^ 2) ≤ W + (A + 4 + (2 * e) * (2 * (2 * e)) + e) := by
    have hl := star_linear hp (m := 2 * e) (by omega) (A + (W + 2) * 2)
    rw [Nat.mul_assoc 2 e] at hl
    have hs := square_bound hp A (show W + 2 ≤ p ^ (W + 2) from (Nat.lt_pow_self hp.one_lt).le)
    have h := Nat.mul_le_mul_left e (star_step hp hs)
    rw [Nat.mul_succ] at h
    omega
  have hx : x + 1 ≤ A * (x + W + 2) ^ 2 := by
    rw [pow_two]
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (show 0 < A by unfold A; omega))
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have h := Nat.mul_le_mul_left e ((star_mono hp hx).trans (star_digits hp K x W hd))
  rw [Nat.mul_add] at h
  rw [Nat.add_assoc]
  exact h.trans (Nat.add_le_add_left hbase _)

private theorem clog_bound (hp : p.Prime) {n d e : ℕ} (hd : d ≤ n + e * Nat.clog p n) :
    Nat.clog p d ≤ Nat.clog p n + e := by
  have hn : Nat.clog p n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_pow_self hp.one_lt).le
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  refine hd.trans (le_trans ?_ (Nat.mul_le_mul (Nat.le_pow_clog hp.one_lt n)
    (show e + 1 ≤ p ^ e from Nat.lt_pow_self hp.one_lt)))
  rw [Nat.mul_succ, Nat.mul_comm n e, Nat.add_comm n]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left e hn) _

private theorem star_half (hp : p.Prime) (n : ℕ) : 2 * star p n ≤ Nat.clog p n + 10 := by
  have h := star_linear hp (m := 2) (by decide) (Nat.clog p n)
  have hs := star_step hp (Nat.le_pow_clog hp.one_lt n)
  omega

/-- Transfer a local estimate at height `H` to an estimate at the original order.
Below half the logarithm the elementary bound on `d - n` suffices. -/
theorem upper_transfer {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (C : ℕ) :
    ∃ D : ℕ, ∀ n d H : ℕ, 2 ≤ n → d ≤ n + e * Nat.clog p n →
      (n ≤ d → (d - n + 1 ≤ H ∧
        (p - 1) * (d - n + 1) + e * star p H ≤ (p - 1) * e * Nat.clog p d + C)) →
      (p - 1) * d + e * star p n ≤ (p - 1) * (n + e * Nat.clog p n) + D := by
  refine ⟨(p - 1) * e * (e + 5) + C + e * 2, ?_⟩
  intro n d H _hn hd hH
  have hdn := Nat.mul_le_mul_left (p - 1) (show d ≤ n + (d - n) by omega)
  rw [Nat.mul_add] at hdn
  rw [Nat.mul_add (p - 1) n, ← Nat.mul_assoc (p - 1) e, Nat.mul_add ((p - 1) * e) e]
  by_cases h : n ≤ d ∧ Nat.clog p n ≤ 2 * H
  · have hlocal := (hH h.1).2
    have hs := star_step hp (h.2.trans (twice_le_pow hp H))
    have hh := Nat.mul_le_mul_left e (show star p n ≤ star p H + 2 by
      have := star_step hp (Nat.le_pow_clog hp.one_lt n)
      omega)
    have hc := Nat.mul_le_mul_left ((p - 1) * e) (clog_bound hp hd)
    rw [Nat.mul_succ] at hlocal
    rw [Nat.mul_add] at hh hc
    omega
  · have ht : 2 * (d - n) ≤ Nat.clog p n := by
      by_cases hnd : n ≤ d
      · have := (hH hnd).1
        omega
      omega
    have hs := star_half hp n
    have ha := Nat.mul_le_mul_left ((p - 1) * e) (show d - n + star p n ≤ Nat.clog p n + 5 by omega)
    rw [Nat.mul_add, Nat.mul_add] at ha
    have hb := Nat.mul_le_mul_right (d - n) (Nat.le_mul_of_pos_right (p - 1) he)
    have hc := Nat.mul_le_mul_right (star p n) (Nat.le_mul_of_pos_left e
      (show 0 < p - 1 by have := hp.two_le; omega))
    omega

end Expo.Third
