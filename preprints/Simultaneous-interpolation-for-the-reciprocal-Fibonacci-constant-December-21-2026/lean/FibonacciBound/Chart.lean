module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
set_option autoImplicit false
open Finset Polynomial
noncomputable section

/- Private Mathlib feasibility check. No OAI or third-party proof imports.
   Indices, weights and leading constants as in reuse.md. -/
namespace MeasureScout

def F (i : ℕ) : ℚ := Nat.fib i

theorem Fsucc (i : ℕ) : F (i+2) = F i + F (i+1) := by
  simp [F, Nat.fib_add_two]

theorem Fpos {i : ℕ} (hi : 0 < i) : 0 < F i := by
  unfold F
  exact_mod_cast Nat.fib_pos.mpr hi

def det (i j : ℕ) : ℚ := F (i+1) * F j - F i * F (j+1)

theorem det_add (i d : ℕ) : det i (i+d) = (-1 : ℚ)^i * F d := by
  induction i with
  | zero => simp [det, F]
  | succ i ih =>
    rw [Nat.succ_add, pow_succ]
    change det (i+1) (i+d+1) = _
    have h : det (i+1) (i+d+1) = -det i (i+d) := by
      unfold det
      rw [Fsucc, Fsucc (i+d)]
      ring
    rw [h, ih]
    ring

theorem det_rev (i j : ℕ) : det i j = -det j i := by unfold det; ring

theorem det_pos_gap {i j : ℕ} (h : i ≤ j) : det i j = (-1 : ℚ)^i * F (j-i) := by
  simpa [Nat.add_sub_of_le h] using det_add i (j-i)

theorem det_ne {i j : ℕ} (h : i ≠ j) : det i j ≠ 0 := by
  rcases h.lt_or_gt with hij | hji
  · rw [det_pos_gap hij.le]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Fpos (by omega)).ne'
  · rw [det_rev, det_pos_gap hji.le]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Fpos (by omega)).ne')

theorem cassini (i : ℕ) : F (i+1)^2 - F i * F (i+1) - F i^2 = (-1 : ℚ)^i := by
  have h := det_add i 1
  unfold det at h
  rw [Fsucc i, show F 1 = 1 by simp [F], mul_one] at h
  linear_combination h

def scale (i : ℕ) : ℚ := F i + F (i+1)

theorem scale_ne (i : ℕ) : scale i ≠ 0 := by
  rw [scale, ← Fsucc]
  exact (Fpos (by omega)).ne'

def node (i : ℕ) : ℚ := F (i+1) / scale i

theorem node_sub (i j : ℕ) : node j - node i = -det i j / (scale j * scale i) := by
  unfold node
  field_simp [scale_ne]
  unfold scale det
  ring

theorem node_injective : Function.Injective node := by
  intro i j e
  by_contra hij
  have h : node j - node i ≠ 0 := by
    rw [node_sub]
    exact div_ne_zero (neg_ne_zero.mpr (det_ne hij)) (mul_ne_zero (scale_ne j) (scale_ne i))
  exact h (sub_eq_zero.mpr e.symm)

def pole (i : ℕ) : ℚ := scale i / F (i+1)

theorem pole_ne (i : ℕ) : pole i ≠ 0 :=
  div_ne_zero (scale_ne i) (Fpos (by omega)).ne'

theorem pole_injective : Function.Injective pole := by
  intro i j h
  apply node_injective
  simpa [pole, node] using congrArg (fun t : ℚ => t⁻¹) h

theorem pole_factor (i j : ℕ) :
    1 - pole i * node j = det i j / (F (i+1) * scale j) := by
  have hi : F (i+1) ≠ 0 := (Fpos (by omega)).ne'
  unfold pole node
  field_simp [hi, scale_ne]
  unfold scale det
  ring

theorem away {i j : ℕ} (h : i ≠ j) : 1 - pole i * node j ≠ 0 := by
  rw [pole_factor]
  exact div_ne_zero (det_ne h) (mul_ne_zero (Fpos (by omega)).ne' (scale_ne j))

def centering : ℚ[X] := X^2 - (1-X)*X - (1-X)^2

theorem centering_eval (i : ℕ) :
    centering.eval (node i) = (-1 : ℚ)^i / scale i ^ 2 := by
  have h : 1 - node i = F i / scale i := by
    unfold node
    field_simp [scale_ne]
    unfold scale
    ring
  simp only [centering, eval_sub, eval_pow, eval_X, eval_mul, eval_one, h]
  rw [← cassini, node]
  field_simp [scale_ne]

def fac (i : ℕ) : ℚ[X] := C (F (i+1)) - C (scale i)*X

theorem eval_fac (i j : ℕ) : (fac i).eval (node j) = det i j / scale j := by
  simp only [fac, eval_sub, eval_C, eval_mul, eval_X, node]
  field_simp [scale_ne]
  unfold scale det
  ring

def num (h : ℕ) (z : Finset ℕ) : ℚ[X] :=
  centering ^ h * ∏ i ∈ z, fac i

def hom (h : ℕ) (z : Finset ℕ) (j : ℕ) : ℚ :=
  ((-1 : ℚ)^j)^h * ∏ i ∈ z, det i j

theorem eval_num (h : ℕ) (z : Finset ℕ) (j : ℕ) :
    (num h z).eval (node j) = hom h z j / scale j ^ (2*h + z.card) := by
  simp only [num, hom, eval_mul, eval_pow, centering_eval, eval_prod, eval_fac, div_pow,
    Finset.prod_div_distrib, Finset.prod_const, div_mul_div_comm, pow_add, pow_mul]

theorem deg_num (h : ℕ) (z : Finset ℕ) :
    (num h z).natDegree ≤ 2*h + z.card := by
  have hQ : centering.natDegree ≤ 2 := by unfold centering; compute_degree
  have hD (i : ℕ) : (fac i).natDegree ≤ 1 := by unfold fac; compute_degree
  unfold num
  refine (natDegree_mul_le).trans (Nat.add_le_add ?_ ?_)
  · rw [natDegree_pow, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hQ
  · refine (natDegree_prod_le z fac).trans ?_
    simpa using Finset.sum_le_sum (s := z) (fun i _ => hD i)

theorem basis_entry (k i m : ℕ) :
    (Lagrange.basisDivisor (node k) (node i)).eval (node m) =
      det i m / det i k * (scale k / scale m) := by
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, node_sub]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, inv_neg]
  field_simp [scale_ne]

/-- The rational interpolation formula, before any division at m.
    No restriction on m. It also evaluates correctly at nodes and zeros. -/
theorem homogeneous (h : ℕ) (z s : Finset ℕ) (m : ℕ) (hd : 2*h + z.card + 1 = s.card) :
    hom h z m =
      ∑ k ∈ s, hom h z k * ∏ i ∈ s.erase k, (det i m / det i k) := by
  have hn : (num h z).natDegree < s.card := (deg_num h z).trans_lt (by omega)
  have hg : (num h z).degree < (s.card : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hn)
  have H := congrArg (Polynomial.eval (node m))
    (Lagrange.eq_interpolate (s := s) (v := node) node_injective.injOn hg)
  rw [eval_num, Lagrange.interpolate_apply, eval_finsetSum] at H
  rw [div_eq_iff (pow_ne_zero _ (scale_ne m))] at H
  rw [H, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hs : (s.erase k).card = 2*h + z.card := by rw [card_erase_of_mem hk]; omega
  simp only [eval_mul, eval_C, eval_num, Lagrange.basis, eval_prod, basis_entry, prod_mul_distrib,
    prod_const, hs, div_pow]
  field_simp [scale_ne]

/-- Centered formula for a simple-pole sum. The set z tracks the zero indices. -/
theorem det_expansion (h : ℕ) (z s : Finset ℕ) (m : ℕ) (hd : 2*h + z.card + 1 = s.card)
    (hm : m ∉ s) :
    hom h z m / ∏ i ∈ s, det i m =
      ∑ k ∈ s, (hom h z k / ∏ i ∈ s.erase k, det i k) / det k m := by
  rw [homogeneous h z s m hd, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hu : ∏ i ∈ s.erase k, det i m ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i hi
    apply det_ne
    intro e
    exact hm (e ▸ (Finset.mem_of_mem_erase hi))
  rw [← div_eq_mul_inv, prod_div_distrib, ← Finset.mul_prod_erase s (fun i => det i m) hk]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp [hu]

theorem range_expansion (h a L c m : ℕ) (ha : 2*h+a=c) (hL : c ≤ L) (hm : L < m) :
    hom h (Finset.Ioc L (L+a)) m / ∏ i ∈ range (c+1), det i m =
      ∑ k ∈ range (c+1), (hom h (Finset.Ioc L (L+a)) k /
        ∏ i ∈ (range (c+1)).erase k, det i k) / det k m := by
  apply det_expansion
  · simp only [Nat.card_Ioc, card_range]
    omega
  · simp only [mem_range]
    omega

/-- Two disjoint intervals of Fibonacci factors. -/
def good (n d : ℕ) : Prop :=
  (6*n < d ∧ d ≤ 7*n) ∨ (3*n < d ∧ 2*d ≤ 7*n)

theorem one_saved {n d : ℕ} (hd : good n d) :
    (7*n)/d + (7*n)/d = (6*n)/d + (8*n)/d + 1 := by
  have h0 : 0 < d := by unfold good at hd; omega
  have floorFact (a k : ℕ) (lo : k*d ≤ a) (hi : a < (k+1)*d) : a/d = k :=
    le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h0).mpr hi))
      ((Nat.le_div_iff_mul_le h0).mpr lo)
  rcases hd with h|h
  · rw [floorFact (6*n) 0 (by omega) (by omega), floorFact (7*n) 1 (by omega) (by omega),
        floorFact (8*n) 1 (by omega) (by omega)]
  · rw [floorFact (6*n) 1 (by omega) (by omega), floorFact (7*n) 2 (by omega) (by omega),
        floorFact (8*n) 2 (by omega) (by omega)]

theorem weight_carry {n d k : ℕ} (hd : good n d) (hk : k ≤ 7*n) :
    (6*n)/d + (8*n-k)/d + k/d + (7*n-k)/d + 1 ≤ (14*n-k)/d + (7*n)/d := by
  have x : (7*n)/d + (7*n-k)/d ≤ (14*n-k)/d := by
    rw [show 14*n-k = 7*n+(7*n-k) by omega]
    exact Nat.div_add_div_le_add_div
  have y : k/d + (8*n-k)/d ≤ (8*n)/d := by
    have h := Nat.div_add_div_le_add_div (x := k) (y := 8*n-k) (z := d)
    rwa [Nat.add_sub_of_le (show k ≤ 8*n by omega)] at h
  have := one_saved hd
  omega

/-- Only the constants. The analytic and integrality hypotheses are separate. -/
theorem fibonacci_threshold :
    0 < 49 - 3 / Real.pi ^ 2 * (64 - (65:ℝ)/4) ∧
    ((389:ℝ)/4) / (49 - 3 / Real.pi ^ 2 * (64 - (65:ℝ)/4)) < 2.822 := by
  have h : (3:ℝ) / Real.pi ^ 2 < 3 / 3.14^2 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith [Real.pi_gt_d2])
  have h' : 0 < 49 - 3 / Real.pi ^ 2 * (64 - (65:ℝ)/4) := by linarith
  exact ⟨h', (div_lt_iff₀ h').mpr (by linarith)⟩

theorem qzeta_threshold :
    0 < 837 - 3 / Real.pi ^ 2 * (1924 - (5921:ℝ)/9) ∧
    (1670:ℝ) / (837 - 3 / Real.pi ^ 2 * (1924 - (5921:ℝ)/9)) < 3.697 := by
  have h : (3:ℝ) / Real.pi ^ 2 < 3 / 3.14^2 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith [Real.pi_gt_d2])
  have h' : 0 < 837 - 3 / Real.pi ^ 2 * (1924 - (5921:ℝ)/9) := by linarith
  exact ⟨h', (div_lt_iff₀ h').mpr (by linarith)⟩

end MeasureScout
