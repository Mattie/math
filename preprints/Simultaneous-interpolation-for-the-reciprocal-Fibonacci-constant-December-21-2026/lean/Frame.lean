module

public import FibonacciBound.Series

@[expose] public section

/- Raw Fibonacci frames. The index k counts down from the highest partialSum. -/
set_option autoImplicit false
open Finset MeasureScout
noncomputable section
namespace FibFrame

def e (k : ℕ) : ℚ := (-1 : ℚ) ^ k

@[simp] theorem e_zero : e 0 = 1 := by simp [e]
@[simp] theorem e_succ (k : ℕ) : e (k+1) = -e k := by simp [e, pow_succ]
theorem e_add (i j : ℕ) : e (i+j) = e i * e j := pow_add _ _ _
@[simp] theorem e_mul (k : ℕ) : e k * e k = 1 := by
  unfold e
  rw [← mul_pow]; norm_num
@[simp] theorem e_twice (k : ℕ) : e (2*k) = 1 := by rw [two_mul, e_add, e_mul]
theorem e_ne (k : ℕ) : e k ≠ 0 := left_ne_zero_of_mul ((e_mul k).trans_ne one_ne_zero)
theorem e_even (k h : ℕ) : e k ^ (2*h) = 1 := by
  rw [pow_mul, sq, e_mul, one_pow]
theorem alt_pow (k : ℕ) : (-e k) ^ k = 1 := by
  induction k with
  | zero => exact pow_zero _
  | succ k ih =>
    rw [e_succ, neg_neg, pow_succ]
    rw [neg_pow] at ih
    simpa [e, mul_comm] using ih

def sign (h k : ℕ) : ℚ := e k ^ (h+1) * ∏ i ∈ range k, e i

@[simp] theorem sign_zero (h : ℕ) : sign h 0 = 1 := by simp [sign]
theorem sign_succ (h k : ℕ) : sign h (k+1) = e (k+1) * e h * sign h k := by
  unfold sign
  rw [prod_range_succ, e_succ, neg_pow, show (-1:ℚ)^(h+1) = -e h from e_succ h]
  ring
theorem sign_height (h k : ℕ) : sign (h+1) k = e k * sign h k := by
  unfold sign
  rw [pow_succ]; ring
theorem sign_sq (h k : ℕ) : sign h k * sign h k = 1 := by
  unfold sign
  rw [mul_mul_mul_comm, ← mul_pow, e_mul, one_pow, one_mul, ← prod_mul_distrib]
  simp

abbrev facF (k : ℕ) : ℚ := (ff k : ℚ)
theorem fac_ne (k : ℕ) : facF k ≠ 0 := by exact_mod_cast (ff_pos k).ne'
theorem fac_step (k : ℕ) : facF (k+1) = facF k * F (k+1) := by
  simp only [facF, cast_ff, prod_range_succ]
@[simp] theorem fac_zero : facF 0 = 1 := by simp [facF, cast_ff]

def rise (a j : ℕ) : ℚ := facF (a+j) / (facF a * facF j)

theorem rise_left (a j : ℕ) : F (a+1) * rise (a+1) j = F (a+j+1) * rise a j := by
  unfold rise
  rw [show a+1+j=a+j+1 by omega, fac_step (a+j), fac_step a]
  field_simp [fac_ne, (Fpos (Nat.succ_pos a)).ne']

theorem rise_right (a j : ℕ) : F (j+1) * rise a (j+1) = F (a+j+1) * rise a j := by
  unfold rise
  rw [← Nat.add_assoc, fac_step (a+j), fac_step j]
  field_simp [fac_ne, (Fpos (Nat.succ_pos j)).ne']

theorem rise_swap (a j : ℕ) : F (j+1) * rise a (j+1) = F (a+1) * rise (a+1) j := by
  rw [rise_left, rise_right]

def band (h c k : ℕ) : ℚ :=
  if k ≤ c then sign h k * facF c / (facF k * facF (c-k)) else 0

@[simp] theorem band_zero (h c : ℕ) : band h c 0 = 1 := by simp [band, (ff_pos c).ne']
theorem band_over (h : ℕ) {c k : ℕ} (hk : c < k) : band h c k = 0 := ite_eq_right (not_le.mpr hk)

theorem band_keep (h c k : ℕ) :
    F (c+1) * band h c k = F (c+1-k) * band h (c+1) k := by
  by_cases hk : k ≤ c
  · unfold band
    rw [ite_eq_left hk, ite_eq_left (by omega : k ≤ c+1), show c+1-k=c-k+1 by omega,
        fac_step c, fac_step (c-k)]
    field_simp [fac_ne, (Fpos (Nat.succ_pos (c-k))).ne']
  · rw [band_over h (by omega : c < k), Nat.sub_eq_zero_of_le (by omega : c+1 ≤ k)]
    simp [F]

theorem band_drop (h c k : ℕ) :
    F (c+1) * band h c k = e (k+1) * e h * F (k+1) * band h (c+1) (k+1) := by
  by_cases hk : k ≤ c
  · unfold band
    rw [ite_eq_left hk, ite_eq_left (by omega : k+1 ≤ c+1), Nat.succ_sub_succ_eq_sub,
        sign_succ, fac_step c, fac_step k]
    have he : ∀ i, e i ^ 2 = 1 := fun i => by rw [sq, e_mul]
    field_simp [(Fpos (Nat.succ_pos k)).ne']
    ring_nf
    simp only [he,mul_one]
  · simp [band_over h (by omega : c < k), band_over h (by omega : c+1 < k+1)]

theorem fib_cross (m d k : ℕ) :
    F (m+d) * F (m+k) = F (m+d+k) * F m + e m * F d * F k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [F]
  | one =>
    have h := det_add m d
    change F (m+1) * F (m+d) - F m * F (m+d+1) = e m * F d at h
    rw [show F 1 = 1 by simp [F]]
    linear_combination h
  | more k h0 h1 =>
    rw [← Nat.add_assoc m k 2, ← Nat.add_assoc (m+d) k 2, Fsucc (m+k), Fsucc (m+d+k), Fsucc k]
    linear_combination h0 + h1

def weight (a h t k : ℕ) : ℚ :=
  band h (a+2*h) k * rise a (a+2*h+t-k)
def row (a h t : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ k ∈ range (a+2*h+1), weight a h t k * f (a+2*h+t-k)
def partialSum (j : ℕ) : ℚ := ∑ i ∈ Ioc 0 j, 1 / F i
def test (u v : ℚ) (j : ℕ) : ℚ := u - v * partialSum j

end FibFrame
