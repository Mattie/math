module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strassmann's bound with Hasse multiplicities

On a closed disk of arbitrary positive real radius, the last index maximizing the
weighted norm of a convergent series bounds every finite sum of orders of vanishing.
Synthetic division by a single root decreases that index by one. Pascal's identity
tracks vanishing of the translated coefficients, including in positive characteristic.
-/

open Filter Topology

namespace Expo.Strassmann

noncomputable section

private theorem last_max {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {k : ℕ} (hk : 0 < f k) :
    ∃ m, (∀ j, f j ≤ f m) ∧ ∀ j > m, f j < f m := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds hk))
  have hmem : k ∈ Finset.range N :=
    Finset.mem_range.2 (lt_of_not_ge fun h => (lt_irrefl _ (hN k h)))
  obtain ⟨i, hi, him⟩ := Finset.exists_max_image _ f ⟨k, hmem⟩
  have hmax : ∀ j, f j ≤ f i := by
    intro j
    rcases lt_or_ge j N with hj | hj
    · exact him j (Finset.mem_range.2 hj)
    · exact (hN j hj).le.trans (him k hmem)
  let t := (Finset.range N).filter (fun j => f j = f i)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩
  have heq := (Finset.mem_filter.1 (t.max'_mem ht)).2
  refine ⟨t.max' ht, ?_, ?_⟩
  · intro j
    rw [heq]
    exact hmax j
  · intro j hj
    rw [heq]
    rcases lt_or_ge j N with hjN | hjN
    · refine (hmax j).lt_of_ne ?_
      intro h
      exact hj.not_ge (t.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjN, h⟩))
    · exact (hN j hjN).trans_le (hmax k)

variable {K : Type*} [NontriviallyNormedField K] {a : ℕ → K} {r : ℝ} {x y : K} {m : ℕ}

/-- A nonzero series convergent on the disk admits a last maximizing index. -/
theorem exists_last_max (hr : 0 < r) (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0))
    (hne : ∃ k, a k ≠ 0) :
    ∃ m, (∀ j, ‖a j‖ * r ^ j ≤ ‖a m‖ * r ^ m) ∧
      ∀ j > m, ‖a j‖ * r ^ j < ‖a m‖ * r ^ m := by
  obtain ⟨k, hk⟩ := hne
  exact last_max ha (k := k) (mul_pos (norm_pos_iff.mpr hk) (pow_pos hr k))

/-- The coefficient of degree `h` in the expansion at `x` on the convergence disk. -/
def hasse (a : ℕ → K) (x : K) (h : ℕ) : K :=
  ∑' j : ℕ, (j.choose h : K) * a j * x ^ (j - h)

/-- The tail with its first power divided out formally, also defined for `x = 0`. -/
private def tail (a : ℕ → K) (x : K) (n : ℕ) : K :=
  ∑' k : ℕ, a (k + n) * x ^ k

private theorem hasse_zero : hasse a x 0 = tail a x 0 := by
  simp [hasse, tail]

private theorem term_bound (hr : 0 < r) (hx : ‖x‖ ≤ r) (a : ℕ → K) (n k : ℕ) :
    ‖a (k + n) * x ^ k‖ * r ^ n ≤ ‖a (k + n)‖ * r ^ (k + n) := by
  rw [norm_mul, norm_pow, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx k) (norm_nonneg _))
    (pow_nonneg hr.le _)

variable [IsUltrametricDist K]

/-- An individual weighted coefficient bounds each weighted tail. -/
private theorem tail_bound (hr : 0 < r)
    (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0)) (hx : ‖x‖ ≤ r) (n : ℕ) :
    ∃ j ≥ n, ‖tail a x n‖ * r ^ n ≤ ‖a j‖ * r ^ j := by
  let f := fun k : ℕ => ‖a (k + n)‖ * r ^ (k + n)
  have hmax : ∃ i, ∀ k, f k ≤ f i := by
    by_cases h : ∃ k, 0 < f k
    · obtain ⟨k, hk⟩ := h
      obtain ⟨i, hi, _⟩ := last_max (ha.comp (tendsto_add_atTop_nat n)) (k := k) hk
      exact ⟨i, hi⟩
    · refine ⟨0, fun k => (not_lt.1 fun hk => h ⟨k, hk⟩).trans ?_⟩
      exact mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  obtain ⟨i, hi⟩ := hmax
  refine ⟨i + n, Nat.le_add_left _ _, (le_div_iff₀ (pow_pos hr n)).mp ?_⟩
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun k =>
    (le_div_iff₀ (pow_pos hr n)).mpr ((term_bound hr hx a n k).trans (hi k))

variable [CompleteSpace K]

private theorem summable_of_bound {f : ℕ → K} {u : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hu : Tendsto u atTop (𝓝 0)) (hb : ∀ j, ‖f j‖ * c ≤ u j) :
    Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => (le_div_iff₀ hc).mpr (hb j)) ?_
  simpa using hu.div_const c

/-- All the translated coefficient series converge, including at the boundary. -/
theorem summable_hasse (hr : 0 < r) (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0))
    (hx : ‖x‖ ≤ r) (h : ℕ) :
    Summable (fun j : ℕ => (j.choose h : K) * a j * x ^ (j - h)) := by
  refine summable_of_bound (pow_pos hr h) ha ?_
  intro j
  rcases lt_or_ge j h with hj | hj
  · simp only [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul, norm_zero]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have H := term_bound hr hx a h (j - h)
  rw [Nat.sub_add_cancel hj] at H
  rw [mul_assoc (j.choose h : K), norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _))
    (pow_nonneg hr.le _)) H

private theorem tail_eq (hr : 0 < r) (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0))
    (hx : ‖x‖ ≤ r) (n : ℕ) :
    tail a x n = a n + x * tail a x (n + 1) := by
  have hs : Summable (fun k : ℕ => a (k + n) * x ^ k) :=
    summable_of_bound (pow_pos hr n) (ha.comp (tendsto_add_atTop_nat n)) (term_bound hr hx a n)
  unfold tail
  rw [hs.tsum_eq_zero_add, zero_add, pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [show k + 1 + n = k + (n + 1) by omega, pow_succ]
  ring

/-- Strict dominance past the last maximum prevents cancellation in that tail. -/
private theorem norm_tail_eq (hr : 0 < r)
    (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0)) (hx : ‖x‖ ≤ r)
    (hlast : ∀ j > m, ‖a j‖ * r ^ j < ‖a m‖ * r ^ m) :
    ‖tail a x m‖ = ‖a m‖ := by
  obtain ⟨j, hj, h⟩ := tail_bound hr ha hx (m + 1)
  have hlt : ‖x * tail a x (m + 1)‖ < ‖a m‖ := by
    apply (mul_lt_mul_iff_left₀ (pow_pos hr m)).mp
    rw [norm_mul, mul_comm ‖x‖]
    refine lt_of_le_of_lt ?_ (h.trans_lt (hlast j hj))
    rw [pow_succ', ← mul_assoc ‖tail a x (m + 1)‖ r]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) (pow_nonneg hr.le _)
  rw [tail_eq hr ha hx m, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le]

/-- Coefficients of the quotient by `X - x` when `x` is a root. -/
private def quotient (a : ℕ → K) (x : K) (j : ℕ) := tail a x (j + 1)

omit [CompleteSpace K] in
private theorem quotient_tendsto (hr : 0 < r)
    (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0)) (hx : ‖x‖ ≤ r) :
    Tendsto (fun j => ‖quotient a x j‖ * r ^ j) atTop (𝓝 0) := by
  choose f hf hle using fun j : ℕ => tail_bound hr ha hx (j + 1)
  have hft : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro i
    exact (eventually_ge_atTop i).mono fun j hj => le_trans hj (le_trans (Nat.le_succ _) (hf j))
  refine squeeze_zero (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
    (g := fun j => (‖a (f j)‖ * r ^ (f j)) / r) ?_ ?_
  · intro j
    rw [le_div_iff₀ hr, mul_assoc, ← pow_succ]
    exact hle j
  · simpa [Function.comp_def] using (ha.comp hft).div_const r

private theorem quotient_max (hr : 0 < r)
    (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0)) (hx : ‖x‖ ≤ r)
    (hm : ∀ j, ‖a j‖ * r ^ j ≤ ‖a (m + 1)‖ * r ^ (m + 1))
    (hlast : ∀ j > m + 1, ‖a j‖ * r ^ j < ‖a (m + 1)‖ * r ^ (m + 1)) :
    (∀ j, ‖quotient a x j‖ * r ^ j ≤ ‖quotient a x m‖ * r ^ m) ∧
    ∀ j > m, ‖quotient a x j‖ * r ^ j < ‖quotient a x m‖ * r ^ m := by
  have heq : ‖quotient a x m‖ = ‖a (m + 1)‖ := norm_tail_eq hr ha hx hlast
  constructor
  · intro j
    obtain ⟨i, _, hi⟩ := tail_bound hr ha hx (j + 1)
    apply (mul_le_mul_iff_left₀ hr).mp
    rw [heq, mul_assoc, mul_assoc, ← pow_succ, ← pow_succ]
    exact hi.trans (hm i)
  · intro j hj
    obtain ⟨i, hij, hi⟩ := tail_bound hr ha hx (j + 1)
    apply (mul_lt_mul_iff_left₀ hr).mp
    rw [heq, mul_assoc, mul_assoc, ← pow_succ, ← pow_succ]
    exact hi.trans_lt (hlast i (by omega))

/-- Recombine the series and its synthetic quotient at an arbitrary center `y`. -/
private theorem hasse_shift (hr : 0 < r)
    (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0)) (hx : ‖x‖ ≤ r)
    (hz : hasse a x 0 = 0) (hy : ‖y‖ ≤ r) (h : ℕ) :
    hasse a y h + x * hasse (quotient a x) y h =
      ∑' j : ℕ, ((j + 1).choose h : K) * quotient a x j * y ^ (j + 1 - h) := by
  have h0 : a 0 + x * quotient a x 0 = 0 := by
    rw [hasse_zero, tail_eq hr ha hx] at hz
    exact hz
  have hs (j : ℕ) : a (j + 1) + x * quotient a x (j + 1) = quotient a x j :=
    (tail_eq hr ha hx (j + 1)).symm
  have he (j : ℕ) : (j.choose h : K) * a j * y ^ (j - h) +
      x * ((j.choose h : K) * quotient a x j * y ^ (j - h)) =
      (j.choose h : K) * (a j + x * quotient a x j) * y ^ (j - h) := by ring
  have hf := summable_hasse hr ha hy h
  have hg := (summable_hasse hr (quotient_tendsto hr ha hx) hy h).mul_left x
  unfold hasse
  rw [← tsum_mul_left, ← hf.tsum_add hg, (hf.add hg).tsum_eq_zero_add,
    he 0, h0, mul_zero, zero_mul, zero_add]
  apply tsum_congr
  intro j
  rw [he, hs]

private theorem hasse_division_zero (hr : 0 < r)
    (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0)) (hx : ‖x‖ ≤ r)
    (hz : hasse a x 0 = 0) (hy : ‖y‖ ≤ r) :
    hasse a y 0 = (y - x) * hasse (quotient a x) y 0 := by
  rw [sub_mul, eq_sub_iff_add_eq, hasse_shift hr ha hx hz hy]
  unfold hasse
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_succ]
  ring

/-- Pascal's identity gives the product rule for translated coefficients. -/
private theorem hasse_division_succ (hr : 0 < r)
    (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0)) (hx : ‖x‖ ≤ r)
    (hz : hasse a x 0 = 0) (hy : ‖y‖ ≤ r) (h : ℕ) :
    hasse a y (h + 1) =
      hasse (quotient a x) y h + (y - x) * hasse (quotient a x) y (h + 1) := by
  have hb := summable_hasse hr (quotient_tendsto hr ha hx) hy
  rw [sub_mul, ← add_sub_assoc, eq_sub_iff_add_eq, hasse_shift hr ha hx hz hy]
  unfold hasse
  rw [← tsum_mul_left, ← (hb h).tsum_add ((hb (h + 1)).mul_left y)]
  apply tsum_congr
  intro j
  rw [Nat.choose_succ_succ', Nat.cast_add,
    show j + 1 - (h + 1) = j - h by omega]
  rcases lt_or_ge j (h + 1) with hj | hj
  · simp [Nat.choose_eq_zero_of_lt hj]
  · rw [show j - h = j - (h + 1) + 1 by omega, pow_succ]
    ring

private theorem quotient_vanishes_away (hr : 0 < r)
    (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0)) (hx : ‖x‖ ≤ r)
    (hz : hasse a x 0 = 0) (hy : ‖y‖ ≤ r) (hne : y ≠ x) {d : ℕ}
    (hv : ∀ h < d, hasse a y h = 0) : ∀ h < d, hasse (quotient a x) y h = 0 := by
  intro h hh
  induction h with
  | zero =>
    have e := hv 0 hh
    rw [hasse_division_zero hr ha hx hz hy] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)
  | succ h ih =>
    have e := hv (h + 1) hh
    rw [hasse_division_succ hr ha hx hz hy, ih (by omega), zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)

/-- **Strassmann's bound with multiplicities.** The points may include any finite
subset of the closed disk. Vanishing of the first `l x` translated coefficients
certifies an order at least `l x`, with zero allowed. -/
theorem sum_orders_le (hr : 0 < r)
    (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0))
    (hm : ∀ j, ‖a j‖ * r ^ j ≤ ‖a m‖ * r ^ m)
    (hlast : ∀ j > m, ‖a j‖ * r ^ j < ‖a m‖ * r ^ m)
    (s : Finset K) (l : K → ℕ) (hs : ∀ x ∈ s, ‖x‖ ≤ r)
    (hzero : ∀ x ∈ s, ∀ h < l x, (∑' j : ℕ, (j.choose h : K) * a j * x ^ (j - h)) = 0) :
    ∑ x ∈ s, l x ≤ m := by
  classical
  change ∀ x ∈ s, ∀ h < l x, hasse a x h = 0 at hzero
  induction m generalizing a l with
  | zero =>
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro x hx
    by_contra h
    have hz := hzero x hx 0 (Nat.pos_of_ne_zero h)
    rw [hasse_zero] at hz
    have he := norm_tail_eq hr ha (hs x hx) hlast
    rw [hz, norm_zero] at he
    have h1 := hlast 1 Nat.zero_lt_one
    rw [← he, zero_mul] at h1
    exact h1.not_ge (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
  | succ m ih =>
    by_cases hp : ∃ x ∈ s, 0 < l x
    · obtain ⟨x, hx, hpos⟩ := hp
      have hxr := hs x hx
      have hz := hzero x hx 0 hpos
      let l' := fun y => if y = x then l y - 1 else l y
      have hv : ∀ y ∈ s, ∀ h < l' y, hasse (quotient a x) y h = 0 := by
        intro y hy
        by_cases hyx : y = x
        · subst y
          simp only [l', ite_true]
          intro h hh
          have e := hzero x hx (h + 1) (by omega)
          simpa only [hasse_division_succ hr ha hxr hz hxr, sub_self, zero_mul, add_zero] using e
        · simp only [l', ite_eq_right hyx]
          exact quotient_vanishes_away hr ha hxr hz (hs y hy) hyx (hzero y hy)
      have hsum : ∑ y ∈ s, l y = (∑ y ∈ s, l' y) + 1 := by
        calc
          _ = ∑ y ∈ s, (l' y + if y = x then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro y _
            by_cases hyx : y = x
            · subst y
              simp only [l', ite_true]
              omega
            · simp [l', hyx]
          _ = _ := by simp [Finset.sum_add_distrib, hx]
      obtain ⟨hmax, hlt⟩ := quotient_max hr ha hxr hm hlast
      rw [hsum]
      exact Nat.succ_le_succ (ih (quotient_tendsto hr ha hxr) hmax hlt l' hv)
    · have hsum : ∑ x ∈ s, l x = 0 :=
        Finset.sum_eq_zero fun x hx => Nat.eq_zero_of_not_pos fun h => hp ⟨x, hx, h⟩
      rw [hsum]
      exact Nat.zero_le _

/-- A zero-existence theorem on this disk suffices to attain the bound.
It is needed only when the last maximizing index is positive. -/
theorem exists_orders_eq (hr : 0 < r)
    (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0))
    (hm : ∀ j, ‖a j‖ * r ^ j ≤ ‖a m‖ * r ^ m)
    (hlast : ∀ j > m, ‖a j‖ * r ^ j < ‖a m‖ * r ^ m)
    (hroot : ∀ (b : ℕ → K) (d : ℕ),
      Tendsto (fun j => ‖b j‖ * r ^ j) atTop (𝓝 0) →
      (∀ j, ‖b j‖ * r ^ j ≤ ‖b d‖ * r ^ d) →
      (∀ j > d, ‖b j‖ * r ^ j < ‖b d‖ * r ^ d) →
      0 < d → ∃ x : K, ‖x‖ ≤ r ∧ (∑' j : ℕ, b j * x ^ j) = 0) :
    ∃ s : Finset K, ∃ l : K → ℕ, (∀ x ∈ s, ‖x‖ ≤ r) ∧ (∀ x ∈ s, 0 < l x) ∧
      (∀ x ∈ s, ∀ h < l x, (∑' j : ℕ, (j.choose h : K) * a j * x ^ (j - h)) = 0) ∧
      ∑ x ∈ s, l x = m := by
  classical
  induction m generalizing a with
  | zero => exact ⟨∅, fun _ => 0, by simp⟩
  | succ m ih =>
    obtain ⟨x, hx, hx0⟩ := hroot a (m + 1) ha hm hlast (Nat.succ_pos _)
    have hz : hasse a x 0 = 0 := by simpa [hasse] using hx0
    obtain ⟨hmax, hlt⟩ := quotient_max hr ha hx hm hlast
    obtain ⟨s, l, hs, hp, hv, hsum⟩ := ih (quotient_tendsto hr ha hx) hmax hlt
    change ∀ y ∈ s, ∀ h < l y, hasse (quotient a x) y h = 0 at hv
    let l' := fun y => (if y ∈ s then l y else 0) + (if y = x then 1 else 0)
    refine ⟨insert x s, l', ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact hx
      · exact hs y h
    · intro y hy
      by_cases hyx : y = x
      · simp [l', hyx]
      · have h := (Finset.mem_insert.mp hy).resolve_left hyx
        simpa [l', h, hyx] using hp y h
    · intro y hy h hh
      change hasse a y h = 0
      by_cases hyx : y = x
      · subst y
        cases h with
        | zero => exact hz
        | succ h =>
          by_cases hxs : x ∈ s
          · simp only [l', hxs, ite_true] at hh
            rw [hasse_division_succ hr ha hx hz hx, sub_self, zero_mul, add_zero]
            exact hv x hxs h (by omega)
          · simp [l', hxs] at hh
      · have hym := (Finset.mem_insert.mp hy).resolve_left hyx
        simp only [l', hym, ite_true, ite_eq_right hyx, add_zero] at hh
        cases h with
        | zero =>
          rw [hasse_division_zero hr ha hx hz (hs y hym), hv y hym 0 hh, mul_zero]
        | succ h =>
          rw [hasse_division_succ hr ha hx hz (hs y hym), hv y hym h (by omega),
            hv y hym (h + 1) hh, mul_zero, add_zero]
    · have he : (insert x s).filter (fun y => y ∈ s) = s := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
      unfold l'
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, he, hsum]
      simp

variable {R r₀ : ℝ}

/-- A last maximizing index on a closed disk. The strict tail implies
that its weighted norm is positive when `r > 0`. -/
def dominant (a : ℕ → K) (r : ℝ) (m : ℕ) : Prop :=
  (∀ j, ‖a j‖ * r ^ j ≤ ‖a m‖ * r ^ m) ∧
    ∀ j > m, ‖a j‖ * r ^ j < ‖a m‖ * r ^ m

/-- Finite counts certified by vanishing of translated coefficients on the open disk. -/
def openCounts (a : ℕ → K) (R : ℝ) : Set ℕ :=
  {k | ∃ (s : Finset K) (l : K → ℕ), (∀ x ∈ s, ‖x‖ < R) ∧
    (∀ x ∈ s, ∀ h < l x, (∑' j : ℕ, (j.choose h : K) * a j * x ^ (j - h)) = 0) ∧
    ∑ x ∈ s, l x = k}

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- A finite subset of the open disk lies in one sufficiently large closed subdisk. -/
theorem exists_cover_radius (hR : 0 < R) (hr₀ : r₀ < R) (s : Finset K)
    (hs : ∀ x ∈ s, ‖x‖ < R) :
    ∃ r : ℝ, 0 < r ∧ r₀ < r ∧ r < R ∧ ∀ x ∈ s, ‖x‖ ≤ r := by
  obtain ⟨r, hr, h⟩ := exists_between (max_lt hR hr₀)
  obtain ⟨hpos, hlo⟩ := max_lt_iff.mp hr
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨r, hpos, hlo, h, by simp⟩
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image (fun x => ‖x‖) hne
  exact ⟨max r ‖x‖, hpos.trans_le (le_max_left _ _), hlo.trans_le (le_max_left _ _),
    max_lt h (hs x hx), fun y hy => (hmax y hy).trans (le_max_right _ _)⟩

/-- A uniform bound on a terminal interval of closed radii bounds every finite
count on the open disk, without a root-existence assumption. -/
theorem sum_orders_le_open (hR : 0 < R)
    (ha : ∀ r : ℝ, 0 < r → r < R → Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0))
    (hbound : ∃ r₀ < R, ∀ r : ℝ, r₀ < r → r < R → ∃ d ≤ m, dominant a r d)
    (s : Finset K) (l : K → ℕ) (hs : ∀ x ∈ s, ‖x‖ < R)
    (hzero : ∀ x ∈ s, ∀ h < l x, (∑' j : ℕ, (j.choose h : K) * a j * x ^ (j - h)) = 0) :
    ∑ x ∈ s, l x ≤ m := by
  obtain ⟨r₀, hr₀, hb⟩ := hbound
  obtain ⟨r, hpos, hlo, hhi, hsr⟩ := exists_cover_radius hR hr₀ s hs
  obtain ⟨d, hd, hm, hlast⟩ := hb r hlo hhi
  exact (sum_orders_le hpos (ha r hpos hhi) hm hlast s l hsr hzero).trans hd

/-- When the last maximizing index stabilizes near the boundary and positive
indices guarantee a root, the stable index counts all zeros with multiplicity. -/
theorem isGreatest_openCounts (hR : 0 < R)
    (ha : ∀ r : ℝ, 0 < r → r < R → Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0))
    (hdom : ∃ r₀ < R, ∀ r : ℝ, r₀ < r → r < R → dominant a r m)
    (hroot : ∀ r : ℝ, 0 < r → r < R → ∀ (b : ℕ → K) (d : ℕ),
      Tendsto (fun j => ‖b j‖ * r ^ j) atTop (𝓝 0) →
      (∀ j, ‖b j‖ * r ^ j ≤ ‖b d‖ * r ^ d) →
      (∀ j > d, ‖b j‖ * r ^ j < ‖b d‖ * r ^ d) →
      0 < d → ∃ x : K, ‖x‖ ≤ r ∧ (∑' j : ℕ, b j * x ^ j) = 0) :
    IsGreatest (openCounts a R) m := by
  obtain ⟨r₀, hr₀, hd⟩ := hdom
  constructor
  · obtain ⟨r, hpos, hlo, hhi, _⟩ := exists_cover_radius hR hr₀ (∅ : Finset K) (by simp)
    obtain ⟨hm, hlast⟩ := hd r hlo hhi
    obtain ⟨s, l, hs, _, hv, hsum⟩ :=
      exists_orders_eq hpos (ha r hpos hhi) hm hlast (hroot r hpos hhi)
    exact ⟨s, l, fun x hx => (hs x hx).trans_lt hhi, hv, hsum⟩
  · intro k hk
    obtain ⟨s, l, hs, hv, rfl⟩ := hk
    exact sum_orders_le_open hR ha
      ⟨r₀, hr₀, fun r hlo hhi => ⟨m, le_rfl, hd r hlo hhi⟩⟩ s l hs hv

end

end Expo.Strassmann
