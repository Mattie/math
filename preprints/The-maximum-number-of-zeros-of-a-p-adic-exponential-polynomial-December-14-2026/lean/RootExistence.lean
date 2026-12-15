module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-!
# Zeros of convergent power series on a closed ultrametric disk

We pass from polynomial factorization to a zero of a power series by successive
approximation. The coefficient of degree `m` keeps its norm under every translation
inside the disk, uniformly over all truncations through that term. This permits
each successive polynomial to have a root close to the preceding approximation,
even in the presence of multiple roots.
-/

open Polynomial Filter Topology

namespace Expo.RootExistence

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {r ε : ℝ} {m : ℕ} {a : ℕ → K} {x : K}

/-- Multiplying by a linear factor whose root is outside the disk preserves
strict dominance of the constant term. -/
private lemma step_dominant (hr : 0 < r) {p : K[X]} {y : K} (hy : r < ‖y‖)
    (hp : ∀ i > 0, ‖p.coeff i‖ * r ^ i < ‖p.eval 0‖) :
    ∀ i > 0, ‖(p * (X - C y)).coeff i‖ * r ^ i < ‖(p * (X - C y)).eval 0‖ := by
  rintro (_ | i) hi
  · exact (lt_irrefl _ hi).elim
  have ha : 0 < ‖p.eval 0‖ :=
    lt_of_le_of_lt (mul_nonneg (norm_nonneg _) hr.le) (by simpa only [pow_one] using hp 1 one_pos)
  have hi' : ‖p.coeff i‖ * r ^ i ≤ ‖p.eval 0‖ := by
    rcases i with _ | i
    · simp [coeff_zero_eq_eval_zero]
    exact (hp _ (Nat.succ_pos _)).le
  rw [coeff_mul_X_sub_C, sub_eq_add_neg, eval_mul, eval_sub, eval_X, eval_C, zero_sub,
    norm_mul, norm_neg]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
    (pow_nonneg hr.le _))
  rw [max_mul_of_nonneg _ _ (pow_nonneg hr.le _), norm_neg, norm_mul]
  refine max_lt ?_ ?_
  · rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hi' hr.le).trans_lt (mul_lt_mul_of_pos_left hy ha)
  · rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (hp _ hi) (hr.trans hy)

private lemma product_dominant (hr : 0 < r) (c : K) (s : Multiset K) :
    let p := C c * (s.map (fun y => X - C y)).prod
    (∀ y : K, ‖y‖ ≤ r → p.eval y ≠ 0) →
    ∀ i > 0, ‖p.coeff i‖ * r ^ i < ‖p.eval 0‖ := by
  dsimp only
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, eval_C]
    intro h i hi
    have hc := h 0 (by simpa using hr.le)
    simpa [coeff_C, hi.ne', hi.ne] using norm_pos_iff.mpr hc
  | cons y s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C y), ← mul_assoc]
    intro h
    apply step_dominant hr
    · exact lt_of_not_ge fun hy => h y hy (by simp)
    · apply ih
      exact fun z hz he => h z hz (by rw [eval_mul, he, zero_mul])

private lemma polynomial_root [IsAlgClosed K] (hr : 0 < r) {p : K[X]} (hm : 0 < m)
    (h : ‖p.eval 0‖ ≤ ‖p.coeff m‖ * r ^ m) : ∃ y : K, ‖y‖ ≤ r ∧ p.eval y = 0 := by
  by_contra! hn
  apply h.not_gt
  have hd := product_dominant hr p.leadingCoeff p.roots
  dsimp only at hd
  rw [← (IsAlgClosed.splits p).eq_prod_roots] at hd
  exact hd hn m hm

omit [IsUltrametricDist K] in
private lemma coeff_pos (hr : 0 < r)
    (hlast : ∀ j > m, ‖a j‖ * r ^ j < ‖a m‖ * r ^ m) : 0 < ‖a m‖ :=
  pos_of_mul_pos_left
    ((mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)).trans_lt
      (hlast (m + 1) (Nat.lt_succ_self m)))
    (pow_nonneg hr.le _)

private def shift (a : ℕ → K) (N : ℕ) (x : K) : K[X] :=
  ∑ j ∈ Finset.range N, C (a j) * (X + C x) ^ j

omit [IsUltrametricDist K] in
private lemma eval_shift (a : ℕ → K) (N : ℕ) (x y : K) :
    (shift a N x).eval y = ∑ j ∈ Finset.range N, a j * (y + x) ^ j := by
  simp only [shift, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]

/-- The order-`m` coefficient of the shifted polynomial has the same norm
as the unshifted one, since all higher terms have smaller weighted norm. -/
private lemma norm_shift_coeff (hr : 0 < r) (hx : ‖x‖ ≤ r) {N : ℕ} (hN : m < N)
    (hlast : ∀ j > m, ‖a j‖ * r ^ j < ‖a m‖ * r ^ m) :
    ‖(shift a N x).coeff m‖ = ‖a m‖ := by
  let b := fun j : ℕ => a j * (x ^ (j - m) * (j.choose m : K))
  have hb := coeff_pos hr hlast
  have hsmall : ∀ j ≠ m, ‖b j‖ < ‖a m‖ := by
    intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · simpa [b, Nat.choose_eq_zero_of_lt h] using hb
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hr.le m)
    calc
      ‖b j‖ * r ^ m ≤ ‖a j‖ * r ^ (j - m) * r ^ m := by
        simp only [b, norm_mul, norm_pow]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg x) _)
          (IsUltrametricDist.norm_natCast_le_one K _)).trans
            (pow_le_pow_left₀ (norm_nonneg x) hx _)
      _ = ‖a j‖ * r ^ j := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h.le]
      _ < _ := hlast j h
  have hs : ‖∑ j ∈ (Finset.range N).erase m, b j‖ < ‖a m‖ := by
    rcases ((Finset.range N).erase m).eq_empty_or_nonempty with h | h
    · simpa [h] using hb
    obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h b
    exact hle.trans_lt (hsmall j (Finset.mem_erase.mp hj).1)
  simp only [shift, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]
  change ‖∑ j ∈ Finset.range N, b j‖ = _
  rw [← Finset.add_sum_erase _ b (Finset.mem_range.mpr hN), show b m = a m by simp [b],
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hs.ne', max_eq_left hs.le]

variable [CompleteSpace K]

private def value (a : ℕ → K) (x : K) := ∑' j : ℕ, a j * x ^ j

/-- A common bound on the omitted terms is a uniform truncation error bound
on the entire disk. -/
private lemma truncate_bound (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0))
    (hx : ‖x‖ ≤ r) {N : ℕ} (hN : ∀ j ≥ N, ‖a j‖ * r ^ j ≤ ε) :
    ‖value a x - ∑ j ∈ Finset.range N, a j * x ^ j‖ ≤ ε := by
  have hterm (j : ℕ) : ‖a j * x ^ j‖ ≤ ‖a j‖ * r ^ j := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx _) (norm_nonneg _)
  have hs : Summable (fun j : ℕ => a j * x ^ j) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun j => norm_nonneg _) hterm ha
  unfold value
  rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun j =>
    (hterm _).trans (hN _ (Nat.le_add_left N j))

private lemma limit_zero (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0))
    {u : ℕ → K} (hu : ∀ n, ‖u n‖ ≤ r) (ht : Tendsto u atTop (𝓝 x))
    (hz : Tendsto (fun n => ‖value a (u n)‖) atTop (𝓝 0)) :
    ‖x‖ ≤ r ∧ value a x = 0 := by
  have hx := le_of_tendsto' ht.norm hu
  refine ⟨hx, norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
  by_contra! hn
  let δ := ‖value a x‖ / 2
  have hδ : 0 < δ := half_pos hn
  apply (half_lt_self hn).not_ge
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds hδ))
  have htr (y : K) (hy : ‖y‖ ≤ r) := truncate_bound ha hy (N := N) (fun j hj => (hN j hj).le)
  let s := fun y : K => ∑ j ∈ Finset.range N, a j * y ^ j
  have hsn : Tendsto (fun n => s (u n)) atTop (𝓝 (s x)) := by
    apply tendsto_finsetSum
    exact fun j _ => tendsto_const_nhds.mul (ht.pow j)
  have hs : ‖s x‖ ≤ δ := by
    apply le_of_tendsto hsn.norm
    filter_upwards [hz.eventually (gt_mem_nhds hδ)] with n hn
    have hb := IsUltrametricDist.norm_add_le_max (s (u n) - value a (u n)) (value a (u n))
    rw [sub_add_cancel, norm_sub_rev] at hb
    exact hb.trans (max_le (htr _ (hu n)) hn.le)
  have hb := IsUltrametricDist.norm_add_le_max (value a x - s x) (s x)
  rw [sub_add_cancel] at hb
  exact hb.trans (max_le (htr x hx) hs)

variable [IsAlgClosed K]

/-- If the value at `x` is small compared with the degree-`m` coefficient
at radius `ε`, an arbitrarily good approximation exists within `ε` of `x`. -/
private lemma improve (hr : 0 < r) (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0))
    (hlast : ∀ j > m, ‖a j‖ * r ^ j < ‖a m‖ * r ^ m) (hpos : 0 < m)
    (hε : 0 < ε) (hεr : ε ≤ r) (hx : ‖x‖ ≤ r) (hx' : ‖value a x‖ ≤ ‖a m‖ * ε ^ m)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ ‖a m‖ * ε ^ m) :
    ∃ y : K, ‖y‖ ≤ r ∧ ‖value a y‖ ≤ δ ∧ dist x y ≤ ε := by
  let N := m + 1
  have hm : m < N := Nat.lt_succ_self m
  obtain ⟨L, hL⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds hδ))
  let M := max L N
  have htr (y : K) (hy : ‖y‖ ≤ r) := truncate_bound ha hy (N := M)
    (ε := δ) (fun j hj => (hL j ((le_max_left L N).trans hj)).le)
  have hp : ‖(shift a M x).eval 0‖ ≤ ‖(shift a M x).coeff m‖ * ε ^ m := by
    rw [eval_shift, zero_add, norm_shift_coeff hr hx (hm.trans_le (le_max_right L N)) hlast]
    let s := ∑ j ∈ Finset.range M, a j * x ^ j
    have hb := IsUltrametricDist.norm_add_le_max (s - value a x) (value a x)
    rw [sub_add_cancel, norm_sub_rev] at hb
    exact hb.trans (max_le ((htr _ hx).trans hδ') hx')
  obtain ⟨z, hz, hzp⟩ := polynomial_root hε hpos hp
  have hy := (IsUltrametricDist.norm_add_le_max z x).trans (max_le (hz.trans hεr) hx)
  refine ⟨z + x, hy, ?_, ?_⟩
  · rw [eval_shift] at hzp
    simpa only [hzp, sub_zero] using htr _ hy
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_right]
    exact hz

end

/-- A series converging on a closed disk has a zero there if the last
index maximizing the weighted coefficient norm is positive. The radius
need not belong to the value group. -/
theorem exists_zero {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [IsAlgClosed K] {a : ℕ → K} {r : ℝ} {m : ℕ}
    (hr : 0 < r) (ha : Tendsto (fun j => ‖a j‖ * r ^ j) atTop (𝓝 0))
    (hm : ∀ j, ‖a j‖ * r ^ j ≤ ‖a m‖ * r ^ m)
    (hlast : ∀ j > m, ‖a j‖ * r ^ j < ‖a m‖ * r ^ m) (hpos : 0 < m) :
    ∃ x : K, ‖x‖ ≤ r ∧ (∑' j : ℕ, a j * x ^ j) = 0 := by
  have hb := coeff_pos hr hlast
  let e := fun n : ℕ => r * (1 / 2 : ℝ) ^ n
  have he (n : ℕ) : 0 < e n := mul_pos hr (pow_pos (half_pos zero_lt_one) n)
  have he' (n : ℕ) : e n ≤ r :=
    mul_le_of_le_one_right hr.le
      (pow_le_one₀ (half_pos zero_lt_one).le (half_lt_self zero_lt_one).le)
  let d := fun n : ℕ => ‖a m‖ * e n ^ m
  let D := fun n => {x : K // ‖x‖ ≤ r ∧ ‖value a x‖ ≤ d n}
  have hstep (n : ℕ) (x : D n) : ∃ y : D (n + 1), dist x.val y.val ≤ e n := by
    have hs : e (n + 1) ≤ e n := by
      unfold e
      rw [pow_succ, ← mul_assoc]
      exact mul_le_of_le_one_right (he n).le (half_lt_self zero_lt_one).le
    have hd : d (n + 1) ≤ d n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (he _).le hs _) hb.le
    obtain ⟨y, hy, hz, hy'⟩ := improve hr ha hlast hpos (he n) (he' n) x.property.1 x.property.2
      (mul_pos hb (pow_pos (he (n + 1)) m)) hd
    exact ⟨⟨y, hy, hz⟩, hy'⟩
  have hzero : ‖value a 0‖ ≤ d 0 := by
    have hv : value a 0 = a 0 := by
      exact (tsum_eq_single 0 (fun j hj => by simp [zero_pow hj])).trans (by simp)
    rw [hv]
    simpa [d, e] using hm 0
  let start : D 0 := ⟨0, by simpa using hr.le, hzero⟩
  let v : ∀ n, D n := Nat.rec (motive := D) start (fun n x => (hstep n x).choose)
  let u : ℕ → K := fun n => (v n).val
  have hu (n : ℕ) : dist (u n) (u (n + 1)) ≤ e n :=
    (hstep n (v n)).choose_spec
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) r (half_lt_self zero_lt_one) hu)
  refine ⟨x, limit_zero ha (fun n => (v n).property.1) hx ?_⟩
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => (v n).property.2)
  have ht : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (half_pos (zero_lt_one : (0 : ℝ) < 1)).le (half_lt_self zero_lt_one)).const_mul r
  simpa only [d, zero_pow hpos.ne', mul_zero] using (ht.pow m).const_mul ‖a m‖

end Expo.RootExistence
