module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A triangular bound for decreasing rows

A marked row reaches the diagonal of the triangle. Every missing cell in row
`h` forces an unmarked row with index at least `h`. Thus the loss is bounded
by the number of weakly increasing pairs of unmarked indices.
-/

namespace Expo.Triangle

open Finset

/-- The triangular number with last summand `j`. -/
def T (j : ℕ) : ℕ := j * (j + 1) / 2

theorem T_succ (j : ℕ) : T (j + 1) = T j + (j + 1) := by
  unfold T
  rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring]
  omega

theorem T_mono : Monotone T := by
  intro i j hij
  exact Nat.div_le_div_right (Nat.mul_le_mul hij (Nat.add_le_add_right hij 1))

theorem T_add (i j : ℕ) : T (i + j) = T i + T j + i * j := by
  induction j with
  | zero => simp [T]
  | succ j ih =>
    rw [← Nat.add_assoc, T_succ (i + j), ih, T_succ j, Nat.mul_succ]
    omega

/-- The cost as a triangle plus a rectangle. -/
theorem cost_eq (A B : ℕ) :
    (B + 1) * (B + 2 + 2 * A) / 2 = T (B + 1) + (B + 1) * A := by
  unfold T
  rw [show (B + 1) * (B + 2 + 2 * A) = (B + 1) * (B + 1 + 1) + 2 * ((B + 1) * A) by ring]
  omega

theorem sum_triangle (k : ℕ) : (∑ h ∈ range k, (k - h)) = T k := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    rw [sum_range_succ', T_succ]
    simp [ih]

theorem sum_tails (U : Finset ℕ) :
    (∑ h ∈ U, (U.filter (h ≤ ·)).card) = T U.card := by
  induction U using Finset.induction_on_min with
  | empty => simp [T]
  | insert a U ha ih =>
    have hn : a ∉ U := fun h ↦ (ha a h).false
    have hmin : (insert a U).filter (a ≤ ·) = insert a U := by
      apply filter_true_of_mem
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (ha i hi).le
    rw [sum_insert hn, hmin, card_insert_of_notMem hn, T_succ, add_comm]
    congr 1
    refine Eq.trans (sum_congr rfl ?_) ih
    intro i hi
    simp [filter_insert, not_le.mpr (ha i hi)]

/-- The deficit in each row counts only pairs of unmarked indices. -/
theorem loss_bound {s : ℕ} {r : ℕ → ℕ} {marks : Finset ℕ}
    (hr : Antitone r) (hv : ∀ h ∈ marks, s - h + 1 ≤ r h) :
    T (s + 1) ≤ (∑ h ∈ range (s + 1), r h) + T ((range (s + 1) \ marks).card) := by
  let U := range (s + 1) \ marks
  let loss := fun h ↦ s + 1 - h - r h
  have hsub : U ⊆ range (s + 1) := sdiff_subset
  have hl : (∑ h ∈ U, loss h) = ∑ h ∈ range (s + 1), loss h := by
    apply sum_subset hsub
    intro h hh hu
    have hm : h ∈ marks := by
      by_contra hno
      exact hu (mem_sdiff.mpr ⟨hh, hno⟩)
    have := hv h hm
    unfold loss
    omega
  have hp : ∀ h ∈ U, loss h ≤ (U.filter (h ≤ ·)).card := by
    intro h _
    have hi : Ico h (s + 1 - r h) ⊆ U.filter (h ≤ ·) := by
      intro i hii
      obtain ⟨hle, hlt⟩ := mem_Ico.mp hii
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega), ?_⟩, hle⟩
      intro hm
      have := (hv i hm).trans (hr hle)
      omega
    have := card_le_card hi
    rw [Nat.card_Ico] at this
    unfold loss
    omega
  calc
    T (s + 1) = ∑ h ∈ range (s + 1), (s + 1 - h) := (sum_triangle _).symm
    _ ≤ ∑ h ∈ range (s + 1), (r h + loss h) := by
      apply sum_le_sum
      intro h _
      unfold loss
      omega
    _ = (∑ h ∈ range (s + 1), r h) + ∑ h ∈ U, loss h := by
      rw [sum_add_distrib, hl]
    _ ≤ (∑ h ∈ range (s + 1), r h) + T U.card := by
      rw [← sum_tails]
      exact Nat.add_le_add_left (sum_le_sum hp) _

/-- The triangular capacity forced by at least `B + 1` marked rows. -/
theorem capacity {A B s n : ℕ} {r : ℕ → ℕ} {marks : Finset ℕ}
    (hs : s = A + B) (hr : Antitone r) (hm : marks ⊆ range (s + 1))
    (hc : B + 1 ≤ marks.card) (hv : ∀ h ∈ marks, s - h + 1 ≤ r h)
    (hn : (∑ h ∈ range (s + 1), r h) ≤ n) :
    (B + 1) * (B + 2 + 2 * A) / 2 ≤ n := by
  have h := loss_bound hr hv
  rw [card_sdiff_of_subset hm, card_range] at h
  have hl := T_mono (show s + 1 - marks.card ≤ A by omega)
  have he : T (s + 1) = T A + T (B + 1) + (B + 1) * A := by
    rw [hs, Nat.add_assoc, T_add, Nat.mul_comm A]
  rw [cost_eq]
  omega

/-- Use the full set of rows reaching the diagonal. -/
theorem capacity_filter {A B s n : ℕ} {r : ℕ → ℕ}
    (hs : s = A + B) (hr : Antitone r)
    (hc : B + 1 ≤ ((range (s + 1)).filter fun h ↦ s - h + 1 ≤ r h).card)
    (hn : (∑ h ∈ range (s + 1), r h) ≤ n) :
    (B + 1) * (B + 2 + 2 * A) / 2 ≤ n :=
  capacity hs hr (filter_subset _ _) hc (fun _ h ↦ (mem_filter.mp h).2) hn

/-- The unique triangular interval for every order in the split range. -/
theorem exists_unique_index {n : ℕ} (hn : 3 ≤ n) :
    ∃! b : ℕ, 1 ≤ b ∧ T (b + 1) ≤ n ∧ n < T (b + 2) := by
  have he : ∃ b : ℕ, 1 ≤ b ∧ T (b + 1) ≤ n ∧ n < T (b + 2) := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, by decide⟩
    | succ n _ ih =>
      obtain ⟨b, hb, hl, hu⟩ := ih
      by_cases h : n + 1 = T (b + 2)
      · refine ⟨b + 1, by omega, h.symm.le, ?_⟩
        rw [show b + 1 + 2 = b + 2 + 1 by omega, T_succ (b + 2)]
        omega
      · exact ⟨b, hb, by omega, by omega⟩
  obtain ⟨b, hb, hl, hu⟩ := he
  refine ⟨b, ⟨hb, hl, hu⟩, ?_⟩
  rintro c ⟨_, hcl, hcu⟩
  rcases lt_trichotomy b c with h | h | h
  · exact False.elim (hu.not_ge ((T_mono (show b + 2 ≤ c + 1 by omega)).trans hcl))
  · exact h.symm
  · exact False.elim (hcu.not_ge ((T_mono (show c + 2 ≤ b + 1 by omega)).trans hl))

/-- The extra unit occurs exactly one step before the next threshold. -/
def bonus (n b : ℕ) : ℕ := if n + 1 = T (b + 2) then 1 else 0

/-- At the largest feasible high digit, the low digit is zero or one. -/
theorem at_index {A n b : ℕ} (hlo : T (b + 1) ≤ n) (hhi : n < T (b + 2)) :
    (b + 1) * (b + 2 + 2 * A) / 2 ≤ n ↔ A ≤ bonus n b := by
  rw [cost_eq]
  have hs : T (b + 2) = T (b + 1) + (b + 2) := T_succ (b + 1)
  rcases (show A = 0 ∨ A = 1 ∨ 2 ≤ A by omega) with rfl | rfl | h
  · simp [hlo]
  · rw [Nat.mul_one]
    unfold bonus
    split <;> omega
  · have := Nat.mul_le_mul_left (b + 1) h
    unfold bonus
    split <;> omega

/-- Maximize the two-digit index subject to the cost bound. -/
theorem optimize {A B n p b : ℕ} (hA : A < p) (hlo : T (b + 1) ≤ n)
    (hhi : n < T (b + 2)) (hcap : (B + 1) * (B + 2 + 2 * A) / 2 ≤ n) :
    B * p + A ≤ b * p + bonus n b := by
  rcases lt_trichotomy B b with h | rfl | h
  · have hmul := Nat.mul_le_mul_right p (show B + 1 ≤ b by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · exact Nat.add_le_add_left ((at_index hlo hhi).mp hcap) _
  · rw [cost_eq] at hcap
    have := T_mono (show b + 2 ≤ B + 1 by omega)
    omega

/-- The maximizing pair fits in the prescribed budget. -/
theorem attainable {n b : ℕ} (hlo : T (b + 1) ≤ n) (hhi : n < T (b + 2)) :
    (b + 1) * (b + 2 + 2 * bonus n b) / 2 ≤ n :=
  (at_index hlo hhi).mpr le_rfl

/-- The maximizing digit sum is in the range required by the moment equations. -/
theorem digit_sum_le {n b : ℕ} (hb : 1 ≤ b) (hlo : T (b + 1) ≤ n) (hhi : n < T (b + 2)) :
    bonus n b + b ≤ n - 2 := by
  have hc := attainable hlo hhi
  rw [cost_eq, T_succ] at hc
  have ht := T_mono hb
  have h1 : T 1 = 1 := rfl
  have he : bonus n b ≤ (b + 1) * bonus n b := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (bonus n b) (show 1 ≤ b + 1 by omega)
  omega

/-- A frequency remains active for the smaller of the two natural cutoffs. -/
def multiplicity (A B u : ℕ) : ℕ := min (B + 1) (A + B + 1 - u)

/-- The first `B + 1` rows fill the triangle, and later rows are empty. -/
def rows (A B h : ℕ) : ℕ := if h ≤ B then A + B + 1 - h else 0

theorem rows_antitone (A B : ℕ) : Antitone (rows A B) := by
  intro i j hij
  unfold rows
  split_ifs <;> omega

/-- Double count the active pairs in the first `k` rows, allowing taller columns. -/
theorem sum_active {α : Type*} (U : Finset α) (d : α → ℕ) (k : ℕ) :
    (∑ h ∈ range k, (U.filter fun u ↦ h < d u).card) = ∑ u ∈ U, min k (d u) := by
  calc
    _ = ∑ h ∈ range k, ∑ u ∈ U, if h < d u then 1 else 0 := by
      simp only [← sum_filter, sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
    _ = ∑ u ∈ U, ∑ h ∈ range k, if h < d u then 1 else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl ?_
      intro u _
      have hf : ((range k).filter (· < d u)) = range (min k (d u)) := by
        ext h
        simp only [mem_filter, mem_range, lt_min_iff]
      rw [← sum_filter, hf, sum_const, Nat.nsmul_eq_mul, Nat.mul_one, card_range]

theorem active_antitone {α : Type*} (U : Finset α) (d : α → ℕ) :
    Antitone fun h ↦ (U.filter fun u ↦ h < d u).card := by
  intro i j hij
  apply card_le_card
  intro u hu
  obtain ⟨hu, hj⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu, hij.trans_lt hj⟩

/-- Apply the marked-row estimate directly to multiplicities on a finite set. -/
theorem capacity_multiplicities {α : Type*} {A B s n : ℕ} (U : Finset α) (d : α → ℕ)
    (hs : s = A + B)
    (hc : B + 1 ≤ ((range (s + 1)).filter fun h ↦
      s - h + 1 ≤ (U.filter fun u ↦ h < d u).card).card)
    (hn : (∑ u ∈ U, d u) ≤ n) : (B + 1) * (B + 2 + 2 * A) / 2 ≤ n := by
  apply capacity_filter hs (active_antitone U d) hc
  rw [sum_active]
  exact (sum_le_sum fun u _ ↦ min_le_right _ (d u)).trans hn

theorem active_of_le {A B p : ℕ} (hp : A + B + 1 ≤ p) (h : ℕ) :
    ((range p).filter fun u ↦ h < multiplicity A B u) = range (rows A B h) := by
  ext u
  simp only [mem_filter, mem_range, multiplicity, lt_min_iff, rows]
  split <;> omega

theorem active (A B h : ℕ) :
    ((range (A + B + 1)).filter fun u ↦ h < multiplicity A B u) = range (rows A B h) :=
  active_of_le le_rfl h

/-- The first `B + 1` indices, and only those, reach the diagonal. -/
theorem marked {A B p : ℕ} (hp : A + B + 1 ≤ p) :
    ((range (A + B + 1)).filter fun h ↦ A + B - h + 1 ≤
      ((range p).filter fun u ↦ h < multiplicity A B u).card) = range (B + 1) := by
  ext h
  simp only [mem_filter, mem_range, active_of_le hp, card_range, rows]
  split <;> omega

theorem total_rows (A B : ℕ) :
    (∑ h ∈ range (A + B + 1), rows A B h) = (B + 1) * (B + 2 + 2 * A) / 2 := by
  rw [cost_eq]
  calc
    _ = ∑ h ∈ range (B + 1), rows A B h := by
      symm
      apply sum_subset (range_mono (show B + 1 ≤ A + B + 1 by omega))
      intro h _ hh
      rw [mem_range] at hh
      simp [rows, show ¬h ≤ B by omega]
    _ = ∑ h ∈ range (B + 1), (B + 1 - h + A) := by
      apply sum_congr rfl
      intro h hh
      rw [mem_range] at hh
      unfold rows
      split <;> omega
    _ = _ := by
      rw [sum_add_distrib, sum_triangle, sum_const, card_range, Nat.nsmul_eq_mul]

/-- The construction uses exactly the triangular budget, including any zero columns. -/
theorem total_multiplicity_of_le {A B p : ℕ} (hp : A + B + 1 ≤ p) :
    (∑ u ∈ range p, multiplicity A B u) = (B + 1) * (B + 2 + 2 * A) / 2 := by
  calc
    _ = ∑ u ∈ range p, min (A + B + 1) (multiplicity A B u) := by
      apply sum_congr rfl
      intro u _
      exact (min_eq_right ((min_le_left _ _).trans (show B + 1 ≤ A + B + 1 by omega))).symm
    _ = ∑ h ∈ range (A + B + 1), ((range p).filter fun u ↦ h < multiplicity A B u).card :=
      (sum_active _ _ _).symm
    _ = _ := by
      simp only [active_of_le hp, card_range]
      exact total_rows A B

theorem total_multiplicity (A B : ℕ) :
    (∑ u ∈ range (A + B + 1), multiplicity A B u) = (B + 1) * (B + 2 + 2 * A) / 2 :=
  total_multiplicity_of_le le_rfl

/-- For every pair of digits in the split range, the capacity test is exact
for numerical profiles. The realizing columns are the explicit multiplicities above. -/
theorem exact_cost {A B n p : ℕ} (hp : n ≤ p) :
    (∃ d : ℕ → ℕ, (∑ u ∈ range p, d u) ≤ n ∧
      B + 1 ≤ ((range (A + B + 1)).filter fun h ↦ A + B - h + 1 ≤
        ((range p).filter fun u ↦ h < d u).card).card) ↔
    (B + 1) * (B + 2 + 2 * A) / 2 ≤ n := by
  constructor
  · rintro ⟨d, hn, hc⟩
    exact capacity_multiplicities (range p) d rfl hc hn
  · intro hc
    have hs : A + B + 1 ≤ p := by
      rw [cost_eq, T_succ] at hc
      have ha : A ≤ (B + 1) * A := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right A (show 1 ≤ B + 1 by omega)
      omega
    refine ⟨multiplicity A B, ?_, ?_⟩
    · rw [total_multiplicity_of_le hs]
      exact hc
    · rw [marked hs, card_range]

/-- Exact maximum for the numerical marked-row problem on `p` columns. -/
theorem numerical_maximum {n b p : ℕ} (hb : 1 ≤ b) (hp : n ≤ p)
    (hlo : T (b + 1) ≤ n) (hhi : n < T (b + 2)) :
    IsGreatest {m : ℕ | ∃ A B : ℕ, A < p ∧ m = B * p + A ∧ ∃ d : ℕ → ℕ,
      (∑ u ∈ range p, d u) ≤ n ∧
      B + 1 ≤ ((range (A + B + 1)).filter fun h ↦ A + B - h + 1 ≤
        ((range p).filter fun u ↦ h < d u).card).card} (b * p + bonus n b) := by
  constructor
  · have h3 : 3 ≤ n := (T_mono (show 2 ≤ b + 1 by omega)).trans hlo
    have := digit_sum_le hb hlo hhi
    exact ⟨bonus n b, b, by omega, rfl, (exact_cost hp).mpr (attainable hlo hhi)⟩
  · rintro m ⟨A, B, hA, rfl, hprofile⟩
    exact optimize hA hlo hhi ((exact_cost hp).mp hprofile)

end Expo.Triangle
