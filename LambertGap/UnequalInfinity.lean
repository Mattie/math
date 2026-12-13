module

public import LambertGap.InfinityDegree
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A sharp finite bound at infinity for the unequal bordered matrix. -/
namespace LambertGap.RootLocal

open Finset
open scoped BigOperators

private def rowPotential (n s : ℤ) : ℤ :=
  if s < 0 then s^2 + 28 * n * s - 308 * n^2
  else (s - 11*n)^2 + 28*n * max (s - 11*n) 0

private def colPotential (n t : ℤ) : ℤ :=
  if t < 0 then t^2 + 22 * n * t
  else (t - 14*n)^2 + 22*n * max (t - 14*n) 0 + 308*n^2

private theorem le_potential_sum {n s t : ℤ} (hn : 0 ≤ n) (h : ¬(s < 0 ∧ t < 0)) :
    2 * (s*t) ≤ rowPotential n s + colPotential n t := by
  unfold rowPotential colPotential
  by_cases hs : s < 0
  · have ht : ¬ t < 0 := fun ht => h ⟨hs, ht⟩
    rw [ite_eq_left hs, ite_eq_right ht]
    nlinarith only [sq_nonneg (s - (t - 14*n)),
      mul_nonneg hn (le_max_right (t - 14*n) 0)]
  rw [ite_eq_right hs]
  by_cases ht : t < 0
  · rw [ite_eq_left ht]
    nlinarith only [sq_nonneg ((s - 11*n) - t),
      mul_nonneg hn (le_max_right (s - 11*n) 0)]
  rw [ite_eq_right ht]
  have ha : 0 ≤ max (s - 11*n) 0 - (s - 11*n) := sub_nonneg.mpr (le_max_left _ _)
  have hb : 0 ≤ max (t - 14*n) 0 - (t - 14*n) := sub_nonneg.mpr (le_max_left _ _)
  nlinarith only [sq_nonneg ((s - 11*n) - (t - 14*n)), mul_nonneg hn ha, mul_nonneg hn hb]

private def quad (b c : ℚ) (i : ℕ) : ℚ := (i : ℚ)^2 + b*i + c

private def quadSum (b c : ℚ) (x : ℚ) : ℚ :=
  x * (x-1) * (2*x-1) / 6 + b*x*(x-1)/2 + c*x

private theorem sum_quad_range (b c : ℚ) (m : ℕ) :
    (∑ i ∈ range m, quad b c i) = quadSum b c m := by
  induction m with
  | zero => norm_num [quadSum]
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold quad quadSum
    push_cast
    ring

private theorem sum_quad_Ico (b c : ℚ) {l r : ℕ} (h : l ≤ r) :
    (∑ i ∈ Ico l r, quad b c i) = quadSum b c r - quadSum b c l := by
  rw [sum_Ico_eq_sub _ h, sum_quad_range, sum_quad_range]

private theorem sum_quad_pieces {a b m : ℕ} (ha : a ≤ b) (hb : b ≤ m)
    (u v x y z w : ℚ) :
    (∑ i ∈ range m, if i < a then quad u v i else if i < b then quad x y i else quad z w i) =
      quadSum u v a + (quadSum x y b - quadSum x y a) +
        (quadSum z w m - quadSum z w b) := by
  let f := fun i => if i < a then quad u v i else if i < b then quad x y i else quad z w i
  change (∑ i ∈ range m, f i) = _
  rw [range_eq_Ico, ← sum_Ico_consecutive f (Nat.zero_le a) (ha.trans hb),
    ← sum_Ico_consecutive f ha hb]
  have h1 : (∑ i ∈ Ico 0 a, f i) = ∑ i ∈ Ico 0 a, quad u v i := by
    apply sum_congr rfl
    intro i hi
    simp only [f, ite_eq_left (mem_Ico.mp hi).2]
  have h2 : (∑ i ∈ Ico a b, f i) = ∑ i ∈ Ico a b, quad x y i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hl, hr⟩ := mem_Ico.mp hi
    simp only [f, ite_eq_right (not_lt.mpr hl), ite_eq_left hr]
  have h3 : (∑ i ∈ Ico b m, f i) = ∑ i ∈ Ico b m, quad z w i := by
    apply sum_congr rfl
    intro i hi
    have hl := (mem_Ico.mp hi).1
    simp only [f, ite_eq_right (not_lt.mpr (ha.trans hl)), ite_eq_right (not_lt.mpr hl)]
  rw [h1, h2, h3, ← range_eq_Ico, sum_quad_range, sum_quad_Ico _ _ ha, sum_quad_Ico _ _ hb]
  abel

private theorem rowPotential_formula (n : ℕ) (i : Fin (unequalSize n)) :
    (rowPotential n (unequalRow n i) : ℚ) =
      if i.val < 9*n then quad (10*n) (-479*(n : ℚ)^2) i
      else if i.val < 17*n then quad (-34*n) (289*(n : ℚ)^2) i
      else quad (-6*n) (-187*(n : ℚ)^2) i := by
  have he : unequalRow n i = (i.val : ℤ) - (9*n : ℕ) +
      (if i.val < 9*n then (0 : ℤ) else (↑(3*n : ℕ))) := rfl
  rw [he]
  by_cases h : i.val < 9*n
  · rw [ite_eq_left h, ite_eq_left h, add_zero, rowPotential, ite_eq_left (by omega)]
    unfold quad
    push_cast
    ring
  rw [ite_eq_right h, ite_eq_right h, rowPotential, ite_eq_right (by omega)]
  by_cases h' : i.val < 17*n
  · rw [ite_eq_left h', max_eq_right (by omega)]
    unfold quad
    push_cast
    ring
  · rw [ite_eq_right h', max_eq_left (by omega)]
    unfold quad
    push_cast
    ring

private theorem colPotential_formula (n : ℕ) (i : Fin (unequalSize n)) :
    (colPotential n (unequalCol n i) : ℚ) =
      if i.val < 8*n then quad (6*n) (-112*(n : ℚ)^2) i
      else if i.val < 17*n then quad (-34*n) (597*(n : ℚ)^2) i
      else quad (-12*n) (223*(n : ℚ)^2) i := by
  have he : unequalCol n i = (i.val : ℤ) - (8*n : ℕ) +
      (if i.val < 8*n then (0 : ℤ) else (↑(5*n : ℕ))) := rfl
  rw [he]
  by_cases h : i.val < 8*n
  · rw [ite_eq_left h, ite_eq_left h, add_zero, colPotential, ite_eq_left (by omega)]
    unfold quad
    push_cast
    ring
  rw [ite_eq_right h, ite_eq_right h, colPotential, ite_eq_right (by omega)]
  by_cases h' : i.val < 17*n
  · rw [ite_eq_left h', max_eq_right (by omega)]
    unfold quad
    push_cast
    ring
  · rw [ite_eq_right h', max_eq_left (by omega)]
    unfold quad
    push_cast
    ring

private theorem potential_total (n : ℕ) :
    (∑ j, rowPotential n (unequalRow n j)) + (∑ j, colPotential n (unequalCol n j)) =
      3418936 * (n : ℤ)^3 - 29669 * (n : ℤ)^2 + 59 * n := by
  suffices he : (∑ j, (rowPotential n (unequalRow n j) : ℚ)) +
      (∑ j, (colPotential n (unequalCol n j) : ℚ)) =
      3418936 * (n : ℚ)^3 - 29669 * (n : ℚ)^2 + 59 * n by exact_mod_cast he
  rw [sum_congr rfl (fun j _ => rowPotential_formula n j),
    sum_congr rfl (fun j _ => colPotential_formula n j)]
  let f : ℕ → ℚ := fun j =>
    if j < 9*n then quad (10*n) (-479*(n : ℚ)^2) j
    else if j < 17*n then quad (-34*n) (289*(n : ℚ)^2) j
    else quad (-6*n) (-187*(n : ℚ)^2) j
  let g : ℕ → ℚ := fun j =>
    if j < 8*n then quad (6*n) (-112*(n : ℚ)^2) j
    else if j < 17*n then quad (-34*n) (597*(n : ℚ)^2) j
    else quad (-12*n) (223*(n : ℚ)^2) j
  change (∑ j : Fin (unequalSize n), f j.val) + (∑ j : Fin (unequalSize n), g j.val) = _
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range g]
  unfold f g unequalSize
  rw [sum_quad_pieces (by omega : 9*n ≤ 17*n) (by omega : 17*n ≤ 177*n),
    sum_quad_pieces (by omega : 8*n ≤ 17*n) (by omega : 17*n ≤ 177*n)]
  unfold quadSum
  push_cast
  ring

/-- Twice the exact upper bound on the degree at infinity for the unequal shape. -/
theorem twice_intDegree_unequal_le {K : Type*} [Field K] (Y : K) (n : ℕ)
    (hne : rationalDeterminant Y (unequalRow n) (unequalCol n) ≠ 0) :
    2 * (rationalDeterminant Y (unequalRow n) (unequalCol n)).intDegree ≤
      3418936 * (n : ℤ)^3 - 29669 * (n : ℤ)^2 + 59 * n := by
  let B : ℤ := 3418936 * (n : ℤ)^3 - 29669 * (n : ℤ)^2 + 59 * n
  have hB : (rationalDeterminant Y (unequalRow n) (unequalCol n)).intDegree ≤ B / 2 := by
    apply intDegree_rationalDeterminant_le _ _ _ _ hne
    intro σ hσ
    have he : (∑ j, rowPotential n (unequalRow n (σ j))) =
        ∑ j, rowPotential n (unequalRow n j) :=
      Equiv.sum_comp σ (fun j => rowPotential n (unequalRow n j))
    have hsum := sum_le_sum (s := (univ : Finset (Fin (unequalSize n))))
      (fun j _ => le_potential_sum (Int.natCast_nonneg n) (hσ j))
    rw [← mul_sum, sum_add_distrib, he, potential_total] at hsum
    change 2 * (∑ j, unequalRow n (σ j) * unequalCol n j) ≤ B at hsum
    omega
  change 2 * (rationalDeterminant Y (unequalRow n) (unequalCol n)).intDegree ≤ B
  omega

end LambertGap.RootLocal
