module

public import ToRows

@[expose] public section

/-! Balanced ternary digits of differences between clean rows. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired.Balanced
open Erdos406Runs.Witness

def low (z : ℤ) : ℤ := (z + 1) % 3 - 1
def next (z : ℤ) : ℤ := (z + 1) / 3

def tail (z : ℤ) : ℕ → ℤ
  | 0 => z
  | i+1 => tail (next z) i

def sdigit (z : ℤ) (i : ℕ) : ℤ := low (tail z i)

lemma low_bounds (z : ℤ) : -1 ≤ low z ∧ low z ≤ 1 := by
  unfold low
  omega

lemma split_low (z : ℤ) : low z + 3 * next z = z := by
  unfold low next
  omega

lemma low_add (u v : ℤ) : low (u + 3*v) = low u := by
  unfold low
  omega

lemma next_add (u v : ℤ) : next (u + 3*v) = next u + v := by
  unfold next
  omega

lemma low_of_signed {u : ℤ} (h : -1 ≤ u ∧ u ≤ 1) : low u = u := by
  unfold low
  omega

lemma next_of_signed {u : ℤ} (h : -1 ≤ u ∧ u ≤ 1) : next u = 0 := by
  unfold next
  omega

lemma tail_succ (z : ℤ) (i : ℕ) : tail z (i+1) = next (tail z i) := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih => simpa only [tail] using ih (next z)

lemma sdigit_shift (z : ℤ) (j i : ℕ) :
    sdigit (3^j*z) i = if j ≤ i then sdigit z (i-j) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    have e : (3:ℤ)^(j+1)*z = 0 + 3*(3^j*z) := by rw [pow_succ']; ring
    cases i with
    | zero => rw [e, sdigit, tail, low_add]; simp [low]
    | succ i =>
      rw [e, sdigit, tail, next_add, show next 0 = 0 by decide, zero_add]
      simpa only [sdigit, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using ih i

lemma bit_div (z : ℤ) (i : ℕ) : bit (z/3) i = bit z (i+1) := by
  rw [bit, bit, pow_succ', Int.ediv_ediv_of_nonneg (by decide)]

lemma sdigit_sub {n : ℕ} {x y : ℤ} (hx : tidy n x) (hy : tidy n y)
    {i : ℕ} (hi : i < n) : sdigit (y-x) i = bit y i - bit x i := by
  induction n generalizing x y i with
  | zero => omega
  | succ n ih =>
    rw [tidy] at hx hy
    have h : -1 ≤ y%3-x%3 ∧ y%3-x%3 ≤ 1 := by omega
    have e : y-x = (y%3-x%3)+3*(y/3-x/3) := by omega
    cases i with
    | zero => rw [e, sdigit, tail, low_add, low_of_signed h]; simp [bit]
    | succ i =>
      rw [e, sdigit, tail, next_add, next_of_signed h, zero_add, ← bit_div, ← bit_div]
      exact ih hx.2 hy.2 (by omega)

def pack : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, e => e 0 + 3 * pack n (fun i => e (i+1))

lemma sdigit_pack {e : ℕ → ℤ} {n : ℕ}
    (h : ∀ i < n, -1 ≤ e i ∧ e i ≤ 1) {i : ℕ} (hi : i < n) :
    sdigit (pack n e) i = e i := by
  induction n generalizing e i with
  | zero => omega
  | succ n ih =>
    have h₀ := h 0 (by omega)
    cases i with
    | zero => rw [pack, sdigit, tail, low_add, low_of_signed h₀]
    | succ i =>
      rw [pack, sdigit, tail, next_add, next_of_signed h₀, zero_add]
      exact ih (e := fun k => e (k+1)) (fun k hk => h _ (by omega)) (by omega)

lemma pack_sub (n : ℕ) (e f : ℕ → ℤ) :
    pack n (fun i => e i - f i) = pack n e - pack n f := by
  induction n generalizing e f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, pack, ih (fun i => e (i+1)) (fun i => f (i+1))]
    ring

lemma pack_tidy {e : ℕ → ℤ} {n : ℕ}
    (h : ∀ i < n, 0 ≤ e i ∧ e i ≤ 1) : tidy n (pack n e) := by
  induction n generalizing e with
  | zero => exact tidy_zero _
  | succ n ih =>
    have h₀ := h 0 (by omega)
    rw [pack, tidy_step, Int.emod_eq_of_lt h₀.1 (by omega),
      Int.ediv_eq_zero_of_lt h₀.1 (by omega), zero_add]
    exact ⟨h₀.2, ih (fun k hk => h _ (by omega))⟩

lemma pack_sdigit (z : ℤ) (n : ℕ) :
    pack n (sdigit z) + 3^n * tail z n = z := by
  induction n generalizing z with
  | zero => simp [pack, tail]
  | succ n ih =>
    rw [pack, tail, pow_succ']
    change low z + 3 * pack n (sdigit (next z)) + 3 * 3^n * tail (next z) n = z
    rw [show low z + 3 * pack n (sdigit (next z)) + 3 * 3^n * tail (next z) n =
      low z + 3 * (pack n (sdigit (next z)) + 3^n * tail (next z) n) by ring,
      ih, split_low]

lemma pack_congr {n : ℕ} {e f : ℕ → ℤ} (h : ∀ i < n, e i = f i) :
    pack n e = pack n f := by
  induction n generalizing e f with
  | zero => rfl
  | succ n ih => rw [pack, pack, h 0 (by omega), ih (fun k hk => h _ (by omega))]

lemma pack_sdigit_modEq (z : ℤ) (n : ℕ) : pack n (sdigit z) ≡ z [ZMOD (3:ℤ)^n] := by
  apply Int.modEq_of_dvd
  refine ⟨tail z n, ?_⟩
  have h := pack_sdigit z n
  linarith only [h]

end Erdos406Runs.Intervals.Paired.Balanced
