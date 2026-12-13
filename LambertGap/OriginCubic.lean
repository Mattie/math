module

public import LambertGap.OriginShapes
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Exact finite sums for the leading origin coefficient of the unequal shape. -/
namespace LambertGap.Origin

open Finset
open scoped BigOperators

private def quadraticSum (a b c : ℚ) (x : ℚ) : ℚ :=
  a * x * (x + 1) * (2 * x + 1) / 6 + b * x * (x + 1) / 2 + c * x

private theorem sum_quadratic_Ioc (a b c : ℚ) {l r : ℕ} (h : l ≤ r) :
    (∑ k ∈ Ioc l r, (a * (k : ℚ)^2 + b * k + c)) =
      quadraticSum a b c r - quadraticSum a b c l := by
  induction r with
  | zero =>
    have hl : l = 0 := Nat.eq_zero_of_le_zero h
    subst l
    simp
  | succ r ih =>
    by_cases hl : l ≤ r
    · rw [sum_Ioc_succ_top hl, ih hl]
      push_cast
      unfold quadraticSum
      ring
    · have he : l = r + 1 := by omega
      subst l
      simp

private def rowPrefix (n : ℕ) (i : Fin (160 * n)) : ℕ := i.val + 3 * n

private def colPrefix (n : ℕ) (i : Fin (160 * n)) : ℕ := i.val + 5 * n

private def tail (n k : ℕ) : ℕ := min (160 * n) (165 * n - k)

private theorem card_tail (n k : ℕ) :
    (univ.filter (fun i => k ≤ colPrefix n i)).card = tail n k := by
  unfold tail
  by_cases h : k - 5 * n < 160 * n
  · let a : Fin (160 * n) := ⟨k - 5 * n, h⟩
    have he : univ.filter (fun i => k ≤ colPrefix n i) = Ici a := by
      ext i
      constructor
      · intro hi
        have hp := (Finset.mem_filter.mp hi).2
        change k ≤ i.val + 5 * n at hp
        apply mem_Ici.mpr
        change k - 5 * n ≤ i.val
        omega
      · intro hi
        have ha := mem_Ici.mp hi
        change k - 5 * n ≤ i.val at ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold colPrefix; omega⟩
    rw [he, Fin.card_Ici]
    change 160 * n - (k - 5 * n) = _
    omega
  · have he : univ.filter (fun i => k ≤ colPrefix n i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hip := i.isLt
      have hi' := (mem_filter.mp hi).2
      unfold colPrefix at hi'
      omega
    rw [he, card_empty]
    omega

private theorem prefixSum_affine (n q : ℕ) (hq : q ≤ 160 * n) :
    (prefixSum (rowPrefix n) q : ℚ) = (3 * (n : ℚ)) * q + (q : ℚ) * (q - 1) / 2 := by
  have he : prefixSum (rowPrefix n) q = ∑ i ∈ range q, (i + 3 * n) := by
    unfold prefixSum
    symm
    apply sum_bij (fun i hi => (⟨i, (mem_range.mp hi).trans_le hq⟩ : Fin (160 * n)))
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩
    · intro i hi j hj hij
      exact congrArg Fin.val hij
    · intro i hi
      exact ⟨i.val, mem_range.mpr (mem_filter.mp hi).2, rfl⟩
    · intro i hi
      rfl
  rw [he, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast
  have hsum := Finset.sum_range_id_mul_two q
  rcases q with _ | q
  · simp
  · have hc : (∑ i ∈ range (q + 1), (i : ℚ)) * 2 = (q + 1 : ℚ) * q := by
      rw [Nat.add_sub_cancel] at hsum
      have hr := congrArg (fun x : ℕ => (x : ℚ)) hsum
      push_cast at hr
      exact hr
    push_cast
    linarith only [hc]

private theorem choose_two_rat (d : ℕ) :
    (d.choose 2 : ℚ) = (d : ℚ) * (d - 1) / 2 := by
  cases d with
  | zero => norm_num
  | succ d =>
    have h : (d + 1).choose 2 * 2 = (d + 1) * d := by
      simpa using (Nat.choose_succ_right_eq (n := d + 1) (k := 1))
    have hr : (((d + 1).choose 2 : ℕ) : ℚ) * 2 = (d + 1 : ℚ) * d := by
      exact_mod_cast h
    push_cast
    linarith

/-- Four quadratic pieces of the continuous cost, evaluated at integer cuts. -/
private def cutQuadratic (n k : ℕ) : ℚ :=
  if k ≤ 5 * n then (k : ℚ)^2 - 163 * n * k + 13280 * (n : ℚ)^2
  else if k ≤ 56 * n then 5 * (k : ℚ)^2 / 2 - 336 * n * k + 28215 * (n : ℚ)^2 / 2
  else if k ≤ 162 * n then (k : ℚ)^2 / 4 - 84 * n * k + 14103 * (n : ℚ)^2 / 2
  else (k : ℚ)^2 / 2 - 165 * n * k + 27225 * (n : ℚ)^2 / 2

private theorem tail_of_le (n k : ℕ) (hk : k ≤ 5 * n) : tail n k = 160 * n := by
  unfold tail
  omega

private theorem tail_of_ge (n k : ℕ) (hk : 5 * n ≤ k) : tail n k = 165 * n - k := by
  unfold tail
  omega

private theorem cutQuadratic_le (n k d : ℕ) (hk : k ≤ 165 * n)
    (hdk : d ≤ k) (hdu : d ≤ tail n k) :
    cutQuadratic n k ≤
      ((tail n k : ℚ) - d)^2 / 2 + 3 * n * ((tail n k : ℚ) - d) + (d : ℚ)^2 / 2 := by
  have hdkr : (d : ℚ) ≤ k := by exact_mod_cast hdk
  have hdur : (d : ℚ) ≤ (tail n k : ℚ) := by exact_mod_cast hdu
  unfold cutQuadratic
  by_cases h1 : k ≤ 5 * n
  · rw [ite_eq_left h1, tail_of_le n k h1]
    push_cast
    have hkr : (k : ℚ) ≤ 5 * n := by exact_mod_cast h1
    have hprod := mul_nonneg (sub_nonneg.mpr hdkr)
      (show 163 * (n : ℚ) - k - d ≥ 0 by linarith)
    nlinarith only [hprod]
  rw [ite_eq_right h1, tail_of_ge n k (by omega), Nat.cast_sub hk]
  push_cast
  rw [tail_of_ge n k (by omega), Nat.cast_sub hk] at hdur
  push_cast at hdur
  by_cases h2 : k ≤ 56 * n
  · rw [ite_eq_left h2]
    have hkr : (k : ℚ) ≤ 56 * n := by exact_mod_cast h2
    have hprod := mul_nonneg (sub_nonneg.mpr hdkr)
      (show 168 * (n : ℚ) - 2 * k - d ≥ 0 by linarith)
    nlinarith only [hprod]
  rw [ite_eq_right h2]
  by_cases h3 : k ≤ 162 * n
  · rw [ite_eq_left h3]
    nlinarith only [sq_nonneg ((d : ℚ) - (168 * n - k) / 2)]
  · rw [ite_eq_right h3]
    have hkr : (162 * n : ℚ) ≤ k := by exact_mod_cast (show 162 * n ≤ k by omega)
    have hprod := mul_nonneg (sub_nonneg.mpr hdur) (show (3 * n : ℚ) - d ≥ 0 by linarith)
    nlinarith only [hprod]

private theorem cut_le_unequal (n k : ℕ) (hk : k ≤ 165 * n) :
    cutQuadratic n k - (tail n k : ℚ) / 2 ≤
      (coreCutCost (rowPrefix n) k (tail n k) : ℚ) := by
  unfold coreCutCost
  let S := range (min k (tail n k) + 1)
  let f := fun d => prefixSum (rowPrefix n) (tail n k - d) + d.choose 2
  have hn : (S.image f).Nonempty := Nonempty.image
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) f
  obtain ⟨d, hd, he⟩ := mem_image.mp (Finset.min'_mem (S.image f) hn)
  have hd' : d ≤ k ∧ d ≤ tail n k := le_min_iff.mp
    (Nat.le_of_lt_succ (mem_range.mp hd))
  have hu : tail n k ≤ 160 * n := min_le_left _ _
  change _ ≤ ((S.image f).min' hn : ℚ)
  rw [← he]
  dsimp only [f]
  rw [Nat.cast_add, prefixSum_affine n _ (by omega), choose_two_rat,
    Nat.cast_sub hd'.2]
  nlinarith only [cutQuadratic_le n k d hk hd'.1 hd'.2]

private theorem sum_cutQuadratic (n : ℕ) :
    (∑ k ∈ Ioc 0 (165 * n), cutQuadratic n k) =
      524068 * (n : ℚ)^3 - 6640 * (n : ℚ)^2 + 107 * n / 4 := by
  rw [← sum_Ioc_consecutive (cutQuadratic n) (show 0 ≤ 5 * n by omega)
      (show 5 * n ≤ 165 * n by omega),
    ← sum_Ioc_consecutive (cutQuadratic n) (show 5 * n ≤ 56 * n by omega)
      (show 56 * n ≤ 165 * n by omega),
    ← sum_Ioc_consecutive (cutQuadratic n) (show 56 * n ≤ 162 * n by omega)
      (show 162 * n ≤ 165 * n by omega)]
  have h1 : (∑ k ∈ Ioc 0 (5 * n), cutQuadratic n k) =
      quadraticSum 1 (-163 * n) (13280 * (n : ℚ)^2) (↑(5 * n : ℕ)) -
        quadraticSum 1 (-163 * n) (13280 * (n : ℚ)^2) (↑(0 : ℕ)) := by
    rw [← sum_quadratic_Ioc _ _ _ (show 0 ≤ 5 * n by omega)]
    apply sum_congr rfl
    intro k hk
    rw [cutQuadratic, ite_eq_left (mem_Ioc.mp hk).2]
    ring
  have h2 : (∑ k ∈ Ioc (5 * n) (56 * n), cutQuadratic n k) =
      quadraticSum (5/2) (-336 * n) (28215 * (n : ℚ)^2/2) (↑(56 * n : ℕ)) -
        quadraticSum (5/2) (-336 * n) (28215 * (n : ℚ)^2/2) (↑(5 * n : ℕ)) := by
    rw [← sum_quadratic_Ioc _ _ _ (show 5 * n ≤ 56 * n by omega)]
    apply sum_congr rfl
    intro k hk
    rw [cutQuadratic, ite_eq_right (not_le.mpr (mem_Ioc.mp hk).1), ite_eq_left (mem_Ioc.mp hk).2]
    ring
  have h3 : (∑ k ∈ Ioc (56 * n) (162 * n), cutQuadratic n k) =
      quadraticSum (1/4) (-84 * n) (14103 * (n : ℚ)^2/2) (↑(162 * n : ℕ)) -
        quadraticSum (1/4) (-84 * n) (14103 * (n : ℚ)^2/2) (↑(56 * n : ℕ)) := by
    rw [← sum_quadratic_Ioc _ _ _ (show 56 * n ≤ 162 * n by omega)]
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_Ioc.mp hk
    rw [cutQuadratic, ite_eq_right (by omega), ite_eq_right (not_le.mpr hk₁), ite_eq_left hk₂]
    ring
  have h4 : (∑ k ∈ Ioc (162 * n) (165 * n), cutQuadratic n k) =
      quadraticSum (1/2) (-165 * n) (27225 * (n : ℚ)^2/2) (↑(165 * n : ℕ)) -
        quadraticSum (1/2) (-165 * n) (27225 * (n : ℚ)^2/2) (↑(162 * n : ℕ)) := by
    rw [← sum_quadratic_Ioc _ _ _ (show 162 * n ≤ 165 * n by omega)]
    apply sum_congr rfl
    intro k hk
    have hk₁ := (mem_Ioc.mp hk).1
    rw [cutQuadratic, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (not_le.mpr hk₁)]
    ring
  rw [h1, h2, h3, h4]
  unfold quadraticSum
  push_cast
  ring

private theorem sum_tail (n : ℕ) :
    (∑ k ∈ Ioc 0 (165 * n), (tail n k : ℚ)) = 13600 * (n : ℚ)^2 - 80 * n := by
  rw [← sum_Ioc_consecutive (fun k => (tail n k : ℚ)) (show 0 ≤ 5 * n by omega)
    (show 5 * n ≤ 165 * n by omega)]
  have h1 : (∑ k ∈ Ioc 0 (5 * n), (tail n k : ℚ)) =
      quadraticSum 0 0 (160 * n) (↑(5 * n : ℕ)) -
        quadraticSum 0 0 (160 * n) (↑(0 : ℕ)) := by
    rw [← sum_quadratic_Ioc _ _ _ (show 0 ≤ 5 * n by omega)]
    apply sum_congr rfl
    intro k hk
    rw [tail_of_le n k (mem_Ioc.mp hk).2]
    push_cast
    ring
  have h2 : (∑ k ∈ Ioc (5 * n) (165 * n), (tail n k : ℚ)) =
      quadraticSum 0 (-1) (165 * n) (↑(165 * n : ℕ)) -
        quadraticSum 0 (-1) (165 * n) (↑(5 * n : ℕ)) := by
    rw [← sum_quadratic_Ioc _ _ _ (show 5 * n ≤ 165 * n by omega)]
    apply sum_congr rfl
    intro k hk
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hk
    rw [tail_of_ge n k hl.le, Nat.cast_sub hr]
    push_cast
    ring
  rw [h1, h2]
  unfold quadraticSum
  push_cast
  ring

private theorem sum_affine_border (m c : ℕ) :
    (∑ j : Fin m, ((j.val : ℚ) + 1) * (c + j.val)) =
      quadraticSum 1 ((c : ℚ) - 1) 0 m := by
  have he : (∑ j : Fin m, ((j.val : ℚ) + 1) * (c + j.val)) =
      ∑ j ∈ Ioc 0 m, (1 * (j : ℚ)^2 + ((c : ℚ) - 1) * j + 0) := by
    apply sum_bij (fun j _ => j.val + 1)
    · intro j _
      exact mem_Ioc.mpr ⟨by omega, j.isLt⟩
    · intro j _ k _ hj
      exact Fin.ext (by omega)
    · intro j hj
      obtain ⟨hl, hr⟩ := mem_Ioc.mp hj
      exact ⟨⟨j - 1, by omega⟩, mem_univ _, by simp; omega⟩
    · intro j _
      push_cast
      ring
  rw [he, sum_quadratic_Ioc _ _ _ (Nat.zero_le m)]
  simp [quadraticSum]

private theorem unequal_border_sum (n : ℕ) :
    (borderPairingCost (unequalRowLabels n) (Nat.le_add_left (8 * n) (160 * n)) : ℚ) +
      (borderPairingCost (unequalColLabels n) (Nat.le_add_left (9 * n) (160 * n)) : ℚ) =
      73873 * (n : ℚ)^3 / 6 + 2789 * (n : ℚ)^2 / 2 - 17 * n / 3 := by
  unfold borderPairingCost unequalRowLabels unequalColLabels
  push_cast
  simp only [Nat.add_sub_cancel]
  push_cast
  have hRow : (∑ j : Fin (8 * n), ((j.val : ℚ) + 1) * ((160 * n + j.val) + 3 * n)) =
      quadraticSum 1 ((163 * n : ℚ) - 1) 0 (8 * n) := by
    convert sum_affine_border (8 * n) (163 * n) using 1
    · apply sum_congr rfl
      intro j _
      push_cast
      ring
    · push_cast
      ring
  have hCol : (∑ j : Fin (9 * n), ((j.val : ℚ) + 1) * ((160 * n + j.val) + 5 * n)) =
      quadraticSum 1 ((165 * n : ℚ) - 1) 0 (9 * n) := by
    convert sum_affine_border (9 * n) (165 * n) using 1
    · apply sum_congr rfl
      intro j _
      push_cast
      ring
    · push_cast
      ring
  rw [hRow, hCol]
  unfold quadraticSum
  ring

private theorem coreOriginCost_cubic_lower (n : ℕ) :
    524068 * (n : ℚ)^3 - 13440 * (n : ℚ)^2 + 267 * n / 4 ≤
      (coreOriginCost (rowPrefix n) (colPrefix n) (174 * n - 1) : ℚ) := by
  have hs : Ioc 0 (165 * n) ⊆ Icc 1 (174 * n - 1) := by
    intro k hk
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hk
    exact mem_Icc.mpr ⟨hl, by omega⟩
  calc
    _ = ∑ k ∈ Ioc 0 (165 * n), (cutQuadratic n k - (tail n k : ℚ) / 2) := by
      rw [sum_sub_distrib, sum_cutQuadratic]
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, sum_tail]
      ring
    _ ≤ ∑ k ∈ Ioc 0 (165 * n), (coreCutCost (rowPrefix n) k (tail n k) : ℚ) :=
      sum_le_sum fun k hk => cut_le_unequal n k (mem_Ioc.mp hk).2
    _ ≤ _ := by
      unfold coreOriginCost
      push_cast
      simp only [card_tail]
      exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.cast_nonneg _

/-- A finite lower bound with the paper's leading origin coefficient at height `160 * n`. -/
theorem unequalOriginCost_cubic_lower (n : ℕ) :
    6141070 * (n : ℤ)^3 - 178014 * (n : ℤ)^2 + 869 * n ≤ 12 * unequalOriginCost n := by
  suffices h : 6141070 * (n : ℚ)^3 - 178014 * (n : ℚ)^2 + 869 * n ≤
      12 * (unequalOriginCost n : ℚ) by exact_mod_cast h
  have hforward : (borderedOriginCost (unequalRowLabels n) (unequalColLabels n)
      (174 * n - 1) : ℚ) ≤ (unequalOriginCost n : ℚ) := by
    exact_mod_cast le_max_left _ _
  unfold borderedOriginCost at hforward
  push_cast at hforward
  change (coreOriginCost (rowPrefix n) (colPrefix n) (174 * n - 1) : ℚ) -
    (borderPairingCost (unequalRowLabels n) (Nat.le_add_left (8 * n) (160 * n)) : ℚ) -
    (borderPairingCost (unequalColLabels n) (Nat.le_add_left (9 * n) (160 * n)) : ℚ) ≤ _ at hforward
  linarith only [hforward, coreOriginCost_cubic_lower n, unequal_border_sum n]

/-- An integer normalization exponent with the paper's leading origin coefficient. -/
def unequalNormalizationExponent (n : ℕ) : ℕ :=
  (n^2 * (3070535 * n - 89007)) / 6

/-- The floor in the normalization exponent costs less than one. -/
theorem unequalNormalizationExponent_bounds (n : ℕ) :
    let budget := 3070535 * (n : ℤ)^3 - 89007 * (n : ℤ)^2
    let scaled := 6 * (unequalNormalizationExponent n : ℤ)
    scaled ≤ budget ∧ budget < scaled + 6 := by
  change 6 * (unequalNormalizationExponent n : ℤ) ≤
      3070535 * (n : ℤ)^3 - 89007 * (n : ℤ)^2 ∧
    3070535 * (n : ℤ)^3 - 89007 * (n : ℤ)^2 <
      6 * (unequalNormalizationExponent n : ℤ) + 6
  have he : (n^2 * (3070535 * n - 89007) : ℕ) =
      (3070535 * (n : ℤ)^3 - 89007 * (n : ℤ)^2) := by
    by_cases hn : n = 0
    · simp [hn]
    · push_cast [Nat.cast_sub (show 89007 ≤ 3070535 * n by omega)]
      ring
  have hm := Nat.mod_add_div (n^2 * (3070535 * n - 89007)) 6
  have hr := Nat.mod_lt (n^2 * (3070535 * n - 89007)) (by decide : 0 < 6)
  change _ + 6 * unequalNormalizationExponent n = _ at hm
  omega

theorem unequalNormalizationExponent_le_originCost (n : ℕ) :
    (unequalNormalizationExponent n : ℤ) ≤ unequalOriginCost n := by
  have hn : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
  have h := (unequalNormalizationExponent_bounds n).1
  have hc := unequalOriginCost_cubic_lower n
  omega

end LambertGap.Origin
