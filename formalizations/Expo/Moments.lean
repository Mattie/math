module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Support bounds for the split residue moments

The coefficient module may have torsion and the scalar ring may have zero divisors.
Two elementary row operations replace any appeal to determinants.
-/

namespace Expo.Moments

open Finset

variable {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Scaling each entry separately cannot create a new nonzero entry. If the
scalar at one nonzero entry is zero, the support decreases strictly. -/
private theorem support_drop [DecidableEq V] {U : Finset ι} {v : ι → V} {c : ι}
    (hc : c ∈ U) (hv : v c ≠ 0) (f : ι → R) (hf : f c = 0) :
    (U.filter fun i => f i • v i ≠ 0).card < (U.filter fun i => v i ≠ 0).card := by
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨hi, hne⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, fun h => hne (by rw [h, smul_zero])⟩
  · intro hs
    have h := (mem_filter.mp (hs (mem_filter.mpr ⟨hc, hv⟩))).2
    exact h (by rw [hf, zero_smul])

/-- The binomial transform, with a fixed set of columns. -/
def row (R : Type*) [CommRing R] [Module R V] (s : ℕ) (v : ℕ → V) (d : ℕ) : V :=
  ∑ h ∈ range (s + 1), (d.choose h : R) • v h

/-- Columns beyond the row index contribute zero. -/
theorem row_eq_sum (R : Type*) [CommRing R] [Module R V] {s d : ℕ}
    (v : ℕ → V) (hd : d ≤ s) :
    row R s v d = ∑ h ∈ range (d + 1), (d.choose h : R) • v h := by
  unfold row
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ hd)) ?_
  intro h _ hh
  rw [mem_range] at hh
  rw [Nat.choose_eq_zero_of_lt (show d < h by omega), Nat.cast_zero, zero_smul]

/-- Invert the unit triangular binomial transform on an initial segment. -/
theorem row_injective_zero (R : Type*) [CommRing R] [Module R V] {s : ℕ} (v : ℕ → V)
    (hz : ∀ d, d ≤ s → row R s v d = 0) (h : ℕ) (hh : h ≤ s) : v h = 0 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have he := hz h hh
    rw [row_eq_sum R v hh, sum_eq_single_of_mem h (mem_range.mpr (Nat.lt_succ_self h)),
      Nat.choose_self, Nat.cast_one, one_smul] at he
    · exact he
    · intro i hi hi'
      rw [mem_range] at hi
      rw [ih i (by omega) (by omega), smul_zero]

private theorem choose_step (R : Type*) [CommRing R] (d h : ℕ) :
    ((d + 1).choose h : R) * (↑(d + 1 : ℕ) - h) = (↑(d + 1 : ℕ) : R) * (d.choose h : R) := by
  by_cases hh : h ≤ d + 1
  · rw [← Nat.cast_sub hh, ← Nat.cast_mul, ← Nat.choose_mul_succ_eq, Nat.cast_mul, mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (show d + 1 < h by omega),
      Nat.choose_eq_zero_of_lt (show d < h by omega), Nat.cast_zero, zero_mul, mul_zero]

/-- Multiplication by `c - h` on column `h` eliminates column `c` and shifts
the last nonzero row up by one whenever the new row index is a unit. -/
theorem row_shift (s : ℕ) (v : ℕ → V) (c : R) (d : ℕ) :
    row R s (fun h => (c - h) • v h) (d + 1) =
      (c - ↑(d + 1 : ℕ)) • row R s v (d + 1) + (↑(d + 1 : ℕ) : R) • row R s v d := by
  unfold row
  rw [smul_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro h _
  rw [← mul_smul, ← mul_smul, ← mul_smul, ← add_smul, ← choose_step R d h,
    mul_comm (c - ↑(d + 1 : ℕ)), ← mul_add, sub_add_sub_cancel]

/-- If the last nonzero binomial row is `A` and `s = A + B < p`, there must
be at least `B + 1` nonzero columns. The ring need not be a domain. -/
theorem binomial_support [DecidableEq V] {p s A B : ℕ} [CharP R p]
    (hp : p.Prime) (hsp : s < p) (hs : s = A + B) (v : ℕ → V)
    (hA : row R s v A ≠ 0) (hz : ∀ d, A < d → d ≤ s → row R s v d = 0) :
    B + 1 ≤ ((range (s + 1)).filter fun h => v h ≠ 0).card := by
  induction B generalizing A v with
  | zero =>
    obtain ⟨c, hc, hvc⟩ := exists_ne_zero_of_sum_ne_zero hA
    exact card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, fun h => hvc (by rw [h, smul_zero])⟩⟩
  | succ B ih =>
    obtain ⟨c, hc, hvc⟩ := exists_ne_zero_of_sum_ne_zero hA
    have hne : v c ≠ 0 := fun h => hvc (by rw [h, smul_zero])
    let v' : ℕ → V := fun h => ((c : R) - h) • v h
    have hu : IsUnit (↑(A + 1 : ℕ) : R) :=
      (CharP.isUnit_natCast_iff hp).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hA' : row R s v' (A + 1) ≠ 0 := by
      unfold v'
      rw [row_shift, hz _ (by omega) (by omega), smul_zero, zero_add, Ne, hu.smul_eq_zero]
      exact hA
    have hz' : ∀ d, A + 1 < d → d ≤ s → row R s v' d = 0 := by
      rintro (_ | d) hd hds
      · omega
      · unfold v'
        rw [row_shift, hz (d + 1) (by omega) hds, hz d (by omega) (by omega),
          smul_zero, smul_zero, add_zero]
    have hlt := support_drop hc hne (fun h => (c : R) - h) (sub_self _)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (A := A + 1) (by omega) v' hA' hz') hlt)

/-- The power moment of a finite weighted family. The points may coincide. -/
def power (U : Finset ι) (x : ι → R) (w : ι → V) (j : ℕ) : V :=
  ∑ i ∈ U, x i ^ j • w i

/-- Multiplication by `X - c` shifts the first nonzero power moment down by one. -/
theorem power_shift (U : Finset ι) (x : ι → R) (w : ι → V) (c : R) (j : ℕ) :
    power U x (fun i => (x i - c) • w i) j =
      power U x w (j + 1) - c • power U x w j := by
  unfold power
  rw [smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [← mul_smul, mul_sub, ← pow_succ, mul_comm _ c, sub_smul, mul_smul]

/-- If the first nonzero power moment has order `k`, at least `k + 1` weights
are nonzero. No assumption on differences of the points is required. -/
theorem power_support [DecidableEq V] (U : Finset ι) (x : ι → R) (w : ι → V) {k : ℕ}
    (hk : power U x w k ≠ 0) (hz : ∀ j, j < k → power U x w j = 0) :
    k + 1 ≤ (U.filter fun i => w i ≠ 0).card := by
  induction k generalizing w with
  | zero =>
    obtain ⟨c, hc, hwc⟩ := exists_ne_zero_of_sum_ne_zero hk
    exact card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, fun h => hwc (by rw [h, smul_zero])⟩⟩
  | succ k ih =>
    obtain ⟨c, hc, hwc⟩ := exists_ne_zero_of_sum_ne_zero hk
    have hne : w c ≠ 0 := fun h => hwc (by rw [h, smul_zero])
    let w' : ι → V := fun i => (x i - x c) • w i
    have hk' : power U x w' k ≠ 0 := by
      unfold w'
      rw [power_shift, hz k (by omega), smul_zero, sub_zero]
      exact hk
    have hz' : ∀ j, j < k → power U x w' j = 0 := by
      intro j hj
      unfold w'
      rw [power_shift, hz (j + 1) (by omega), hz j (by omega), smul_zero, sub_zero]
    have hlt := support_drop hc hne (fun i => x i - x c) (sub_self _)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih w' hk' hz') hlt)

/-- Residue expansion at total digit sum `t` and units digit `d ≤ t`.
The set `U h` lists the residues whose multiplicity exceeds `h`. -/
def splitRow (U : ℕ → Finset ι) (x : ι → R) (w : ℕ → ι → V) (t d : ℕ) : V :=
  row R t (fun h => power (U h) x (w h) (t - h)) d

/-- Write the row using only the columns `0, …, d`. -/
theorem splitRow_eq_sum (U : ℕ → Finset ι) (x : ι → R) (w : ℕ → ι → V)
    {t d : ℕ} (hd : d ≤ t) :
    splitRow U x w t d =
      ∑ h ∈ range (d + 1), (d.choose h : R) • ∑ i ∈ U h, x i ^ (t - h) • w h i :=
  row_eq_sum R (fun h => power (U h) x (w h) (t - h)) hd

/-- Vanishing on the smaller digit sums forces the low power moments to vanish. -/
theorem earlier_power_zero {s : ℕ} (U : ℕ → Finset ι) (x : ι → R) (w : ℕ → ι → V)
    (hlo : ∀ t, t < s → ∀ d, d ≤ t → splitRow U x w t d = 0)
    (h j : ℕ) (hj : j < s - h) : power (U h) x (w h) j = 0 := by
  have he := row_injective_zero R (s := h + j)
    (fun i => power (U i) x (w i) (h + j - i)) (hlo (h + j) (by omega)) h (by omega)
  simpa using he

/-- A nonzero row at `(s,A)` with all cheaper rows zero forces at least
`B + 1` levels to have the stated minimum length. No nesting of the sets
`U h` is needed until the subsequent triangular count. -/
theorem marked_rows {p s A B : ℕ} [CharP R p] (hp : p.Prime) (hsp : s < p)
    (hs : s = A + B) (U : ℕ → Finset ι) (x : ι → R) (w : ℕ → ι → V)
    (hlo : ∀ t, t < s → ∀ d, d ≤ t → splitRow U x w t d = 0)
    (hA : splitRow U x w s A ≠ 0)
    (hz : ∀ d, A < d → d ≤ s → splitRow U x w s d = 0) :
    B + 1 ≤ ((range (s + 1)).filter fun h => s - h + 1 ≤ (U h).card).card := by
  classical
  refine (binomial_support (R := R) hp hsp hs
    (fun h => power (U h) x (w h) (s - h)) hA hz).trans (card_le_card ?_)
  intro h hh
  obtain ⟨hr, hne⟩ := mem_filter.mp hh
  refine mem_filter.mpr ⟨hr, ?_⟩
  exact (power_support (U h) x (w h) hne (earlier_power_zero U x w hlo h)).trans
    (card_filter_le _ _)

/-- Evaluate the weighted Hasse derivatives of the monomial `X^n`. -/
def hasseRow (U : Finset ι) (m : ι → ℕ) (x : ι → R) (w : ℕ → ι → V) (n : ℕ) : V :=
  ∑ i ∈ U, ∑ h ∈ range (m i), ((n.choose h : R) * x i ^ (n - h)) • w h i

/-- Group the summands by derivative order. -/
theorem hasse_eq_sum_levels {p : ℕ} (U : Finset ι) (m : ι → ℕ) (x : ι → R)
    (w : ℕ → ι → V) (hm : ∀ i ∈ U, m i ≤ p) (n : ℕ) :
    hasseRow U m x w n =
      ∑ h ∈ range p, (n.choose h : R) • power (U.filter fun i => h < m i) x (w h) (n - h) := by
  unfold hasseRow power
  simp_rw [smul_sum, ← mul_smul, sum_filter]
  symm
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  have he : ((range p).filter fun h => h < m i) = range (m i) := by
    ext h
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun hlt => ⟨hlt.trans_le (hm i hi), hlt⟩⟩
  rw [← sum_filter, he]

private theorem choose_step_right (R : Type*) [CommRing R] (n h : ℕ) :
    (n.choose (h + 1) : R) * ↑(h + 1 : ℕ) = (n.choose h : R) * ((n : R) - h) := by
  rw [← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul]
  by_cases hh : h ≤ n
  · rw [Nat.cast_sub hh]
  · rw [Nat.choose_eq_zero_of_lt (show n < h by omega), Nat.cast_zero, zero_mul, zero_mul]

/-- For orders below `p`, congruent exponents have the same binomial coefficient
in characteristic `p`. Only the integers from 1 through the order are cancelled. -/
theorem choose_cast_eq {p n d h : ℕ} [CharP R p] (hp : p.Prime) (hnd : (n : R) = d)
    (hh : h < p) : (n.choose h : R) = (d.choose h : R) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hu : IsUnit (↑(h + 1 : ℕ) : R) :=
      (CharP.isUnit_natCast_iff hp).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hh)
    apply hu.mul_left_inj.mp
    rw [choose_step_right, choose_step_right, ih (by omega), hnd]

/-- At split residues fixed by Frobenius and with multiplicities at most `p`,
the Hasse row at `(t - d) * p + d` is the binomial transform at level `t`.
This requires only the units digit `d` to lie below `p`. -/
theorem hasse_eq_splitRow {p t d : ℕ} [CharP R p] (hp : p.Prime)
    (U : Finset ι) (m : ι → ℕ) (x : ι → R) (w : ℕ → ι → V)
    (hm : ∀ i ∈ U, m i ≤ p) (hx : ∀ i ∈ U, x i ^ p = x i) (hd : d ≤ t) (hdp : d < p) :
    hasseRow U m x w ((t - d) * p + d) =
      splitRow (fun h => U.filter fun i => h < m i) x w t d := by
  let n := (t - d) * p + d
  have hnd : (n : R) = d := by
    rw [show n = (t - d) * p + d from rfl, Nat.cast_add, Nat.cast_mul,
      CharP.cast_eq_zero R p, mul_zero, zero_add]
  rw [hasse_eq_sum_levels U m x w hm, splitRow_eq_sum _ x w hd]
  symm
  trans ∑ h ∈ range (d + 1), (n.choose h : R) •
    power (U.filter fun i => h < m i) x (w h) (n - h)
  · refine sum_congr rfl ?_
    intro h hh
    rw [mem_range] at hh
    rw [choose_cast_eq hp hnd (show h < p by omega)]
    congr 1
    unfold power
    refine sum_congr rfl ?_
    intro i hi
    have hen : n - h = p * (t - d) + (d - h) := by
      unfold n
      rw [Nat.mul_comm]
      omega
    rw [hen, pow_add, pow_mul, hx i (mem_filter.mp hi).1, ← pow_add,
      show t - d + (d - h) = t - h by omega]
  · refine sum_subset (range_mono hdp) ?_
    intro h hh hhd
    rw [mem_range] at hh hhd
    rw [choose_cast_eq hp hnd hh, Nat.choose_eq_zero_of_lt (show d < h by omega),
      Nat.cast_zero, zero_smul]

/-- The marked-level bound directly from the weighted monomial derivatives. -/
theorem hasse_marked_rows {p s A B : ℕ} [CharP R p] (hp : p.Prime) (hsp : s < p)
    (hs : s = A + B) (U : Finset ι) (m : ι → ℕ) (x : ι → R) (w : ℕ → ι → V)
    (hm : ∀ i ∈ U, m i ≤ p) (hx : ∀ i ∈ U, x i ^ p = x i)
    (hlo : ∀ t, t < s → ∀ d, d ≤ t → hasseRow U m x w ((t - d) * p + d) = 0)
    (hA : hasseRow U m x w (B * p + A) ≠ 0)
    (hz : ∀ d, A < d → d ≤ s → hasseRow U m x w ((s - d) * p + d) = 0) :
    B + 1 ≤ ((range (s + 1)).filter fun h => s - h + 1 ≤ (U.filter fun i => h < m i).card).card := by
  apply marked_rows hp hsp hs (fun h => U.filter fun i => h < m i) x w
  · intro t ht d hd
    rw [← hasse_eq_splitRow hp U m x w hm hx hd (by omega)]
    exact hlo t ht d hd
  · rw [← hasse_eq_splitRow hp U m x w hm hx (show A ≤ s by omega) (by omega),
      show s - A = B by omega]
    exact hA
  · intro d hd hds
    rw [← hasse_eq_splitRow hp U m x w hm hx hds (by omega)]
    exact hz d hd hds

private theorem pow_add_period {p e : ℕ} (hp : 0 < p) (x : R) (hx : x ^ p = x)
    (he : 0 < e) (k : ℕ) : x ^ (e + k * (p - 1)) = x ^ e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc,
      show e + k * (p - 1) + (p - 1) = e + k * (p - 1) - 1 + p by omega,
      pow_add, hx, ← pow_succ, Nat.sub_add_cancel (by omega), ih]

/-- Fold all powers beginning with `p²` down by one digit place. The remainder
`r` is arbitrary, and the proof includes the residue zero. -/
theorem hasse_high_reduce {p : ℕ} [CharP R p] (hp : p.Prime)
    (U : Finset ι) (m : ι → ℕ) (x : ι → R) (w : ℕ → ι → V)
    (hm : ∀ i ∈ U, m i ≤ p) (hx : ∀ i ∈ U, x i ^ p = x i) (k r : ℕ) :
    hasseRow U m x w (k * p ^ 2 + r) = hasseRow U m x w (k * p + r) := by
  by_cases hk : k = 0
  · simp [hk]
  rw [hasse_eq_sum_levels U m x w hm, hasse_eq_sum_levels U m x w hm]
  refine sum_congr rfl ?_
  intro h hh
  rw [mem_range] at hh
  have he : (↑(k * p ^ 2 + r : ℕ) : R) = ↑(k * p + r : ℕ) := by
    simp
  rw [choose_cast_eq hp he hh]
  congr 1
  unfold power
  refine sum_congr rfl ?_
  intro i hi
  have hkp : p ≤ k * p := Nat.le_mul_of_pos_left p (by omega)
  have hpos : 0 < k * p + r - h := by omega
  have hexp : k * p ^ 2 + r - h = k * p + r - h + k * p * (p - 1) := by
    have hpp : k * p ≤ k * p * p := Nat.le_mul_of_pos_right _ hp.pos
    rw [Nat.mul_sub, Nat.mul_one, pow_two, ← Nat.mul_assoc]
    omega
  rw [hexp, pow_add_period hp.pos (x i) (hx i (mem_filter.mp hi).1) hpos]

end Expo.Moments
