module

public import LambertGap.Statement
public import LambertGap.Determinant
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The double series represented by the kernel at the Lambert value. -/
namespace LambertGap

open scoped BigOperators

private noncomputable def weightedTerm (p : ℝ) (s j : ℕ) : ℝ :=
  (p⁻¹)^(s*(j+1)) / (p^(j+1)-1)

private theorem summable_weightedTerm {p : ℝ} (hp : 1 < p) (s : ℕ) :
    Summable (weightedTerm p s) := by
  apply (summable_lambertSeries hp).of_nonneg_of_le
  · intro j
    exact div_nonneg (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hp).le) _)
      (sub_pos.mpr (one_lt_pow₀ hp (Nat.succ_ne_zero _))).le
  · intro j
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr (one_lt_pow₀ hp (Nat.succ_ne_zero _))).le
    exact pow_le_one₀ (inv_nonneg.mpr (zero_lt_one.trans hp).le) (inv_lt_one_of_one_lt₀ hp).le

private theorem inv_pow_geometric {p : ℝ} (hp : 1 < p) (k : ℕ) (hk : 0 < k) :
    (∑' j : ℕ, (p⁻¹)^(k*(j+1))) = 1/(p^k-1) := by
  have hpk := one_lt_pow₀ hp hk.ne'
  have hpos : 0 < p^k := zero_lt_one.trans hpk
  simp_rw [pow_mul, inv_pow p, pow_succ', tsum_mul_left]
  rw [tsum_geometric_of_lt_one (inv_nonneg.mpr hpos.le) (inv_lt_one_of_one_lt₀ hpk)]
  field_simp

private theorem weightedTerm_succ {p : ℝ} (hp : 1 < p) (s j : ℕ) :
    weightedTerm p (s+1) j = weightedTerm p s j - (p⁻¹)^((s+1)*(j+1)) := by
  have hpk := one_lt_pow₀ hp (Nat.succ_ne_zero j)
  have hpk0 : p^(j+1) ≠ 0 := (zero_lt_one.trans hpk).ne'
  have hden : p^(j+1)-1 ≠ 0 := (sub_pos.mpr hpk).ne'
  have hpow : (p⁻¹)^((s+1)*(j+1)) = (p⁻¹)^(s*(j+1)) * (p^(j+1))⁻¹ := by
    rw [Nat.add_mul, one_mul, pow_add, inv_pow p (j+1)]
  unfold weightedTerm
  rw [hpow]
  field_simp
  ring

private theorem tsum_weightedTerm {p : ℝ} (hp : 1 < p) (s : ℕ) :
    (∑' j, weightedTerm p s j) =
      lambertValue p + ∑ i ∈ Finset.range s, 1/(1-p^(i+1)) := by
  induction s with
  | zero => simp [weightedTerm, lambertValue]
  | succ s ih =>
    have hg : Summable (fun j : ℕ => (p⁻¹)^((s+1)*(j+1))) := by
      have hpk : 1 < p^(s+1) := one_lt_pow₀ hp (Nat.succ_ne_zero _)
      have h := (summable_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hpk).le)
        (inv_lt_one_of_one_lt₀ hpk)).mul_left ((p^(s+1))⁻¹)
      have he : (fun j : ℕ => (p⁻¹)^((s+1)*(j+1))) =
          (fun j => (p^(s+1))⁻¹ * (p^(s+1))⁻¹ ^ j) := by
        funext j
        rw [pow_mul, inv_pow p (s+1), pow_succ']
      rw [he]
      exact h
    simp_rw [weightedTerm_succ hp s, (summable_weightedTerm hp s).tsum_sub hg, ih,
      inv_pow_geometric hp (s+1) (Nat.succ_pos s), Finset.sum_range_succ]
    rw [show 1 - p^(s+1) = -(p^(s+1)-1) by ring, div_neg]
    ring

private theorem scale_weightedTerm_before {p : ℝ} (hp : 1 < p) (s t j : ℕ) (hj : j < t) :
    p^(s*t) * weightedTerm p s j = p^(s*(t-1-j)) / (p^(j+1)-1) := by
  have hst : s*t = s*(t-1-j) + s*(j+1) := by rw [← Nat.mul_add]; congr 1; omega
  have hp0 := (zero_lt_one.trans hp).ne'
  rw [weightedTerm, ← mul_div_assoc, inv_pow]
  conv_lhs => rw [hst, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), mul_one]

private theorem scale_weightedTerm_after {p : ℝ} (hp : 1 < p) (s t j : ℕ) :
    p^(s*t) * weightedTerm p s (j+t) = (p⁻¹)^(s*(j+1)) / (p^(j+t+1)-1) := by
  have he : s*(j+t+1) = s*t + s*(j+1) := by ring
  have hp0 := (zero_lt_one.trans hp).ne'
  rw [weightedTerm, ← mul_div_assoc, he, pow_add, inv_pow p (s*t), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul]

/-- The finite Lambert kernel at the Lambert value is the scaled shifted tail. -/
theorem coreEntry_lambertValue_eq_shifted_tail {p : ℝ} (hp : 1 < p) (s t : ℕ) :
    coreEntry p (lambertValue p) s t =
      ∑' j : ℕ, (p⁻¹)^(s*(j+1)) / (p^(j+t+1)-1) := by
  have hsplit := (summable_weightedTerm hp s).sum_add_tsum_nat_add t
  rw [tsum_weightedTerm hp s] at hsplit
  have hseries : (∑' j, (p⁻¹)^(s*(j+1)) / (p^(j+t+1)-1)) =
        p^(s*t) * ∑' j, weightedTerm p s (j+t) := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun j => (scale_weightedTerm_after hp s t j).symm)
  have htail : (∑' (j : ℕ), weightedTerm p s (j+t)) =
      lambertValue p + (∑ i ∈ Finset.range s, 1/(1-p^(i+1))) -
        (∑ i ∈ Finset.range t, weightedTerm p s i) := by linarith only [hsplit]
  rw [hseries, htail]
  unfold coreEntry
  rw [mul_sub, Finset.mul_sum, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect
    (fun j => p^(s*j) / (1 - p^(t-j)))]
  apply Finset.sum_congr rfl
  intro j hj
  have hjt := Finset.mem_range.mp hj
  rw [scale_weightedTerm_before hp s t j hjt,
    show t - (t-1-j) = j+1 by omega, show 1 - p^(j+1) = -(p^(j+1)-1) by ring,
    div_neg]

/-- The kernel in the nonnegative block equals the paper's positive double tail. -/
theorem coreEntry_lambertValue_eq_double_tail {p : ℝ} (hp : 1 < p) (s t : ℕ) :
    coreEntry p (lambertValue p) s t =
      ∑' j : ℕ, ∑' i : ℕ, (p⁻¹)^((i+1)*(j+1)+s*(j+1)+t*(i+1)) := by
  rw [coreEntry_lambertValue_eq_shifted_tail hp s t]
  apply tsum_congr
  intro j
  have he (i : ℕ) : (i+1)*(j+1)+s*(j+1)+t*(i+1) =
      s*(j+1)+(j+t+1)*(i+1) := by ring
  rw [← mul_one_div, ← inv_pow_geometric hp (j+t+1) (Nat.succ_pos _), ← tsum_mul_left]
  exact tsum_congr (fun i => by rw [he i, pow_add])

/-- Truncate both geometric axes of the positive real kernel. -/
noncomputable def truncatedCore (q : ℝ) (s t N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, q^((i+1)*(j+1)+s*(j+1)+t*(i+1))

private theorem summable_double_tail {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (s t : ℕ) :
    Summable (fun z : ℕ × ℕ => q^((z.2+1)*(z.1+1)+s*(z.1+1)+t*(z.2+1))) := by
  have hg := summable_geometric_of_lt_one hq0 hq1
  apply (hg.mul_of_nonneg hg (fun _ => pow_nonneg hq0 _) (fun _ => pow_nonneg hq0 _)).of_nonneg_of_le
  · intro _
    positivity
  · intro z
    rw [← pow_add]
    let a := z.1+z.2
    let b := (z.2+1)*(z.1+1)+s*(z.1+1)+t*(z.2+1)
    have hab : a ≤ b := by dsimp [a, b]; nlinarith
    change q^b ≤ q^a
    conv_lhs => rw [show b = a+(b-a) by omega, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1.le)

theorem tendsto_truncatedCore {p : ℝ} (hp : 1 < p) (s t : ℕ) :
    Filter.Tendsto (truncatedCore p⁻¹ s t) Filter.atTop
      (nhds (coreEntry p (lambertValue p) s t)) := by
  let q := p⁻¹
  let f := fun z : ℕ × ℕ => q^((z.2+1)*(z.1+1)+s*(z.1+1)+t*(z.2+1))
  have hq0 : 0 ≤ q := inv_nonneg.mpr (zero_lt_one.trans hp).le
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hp
  have hsum : Summable f := summable_double_tail hq0 hq1 s t
  have hprod : (∑' j : ℕ, ∑' i : ℕ, f (j,i)) = ∑' z, f z :=
    (hsum.tsum_prod' (fun j => hsum.prod_factor j)).symm
  rw [coreEntry_lambertValue_eq_double_tail hp s t]
  change Filter.Tendsto (truncatedCore q s t) Filter.atTop (nhds (∑' j : ℕ, ∑' i : ℕ, f (j,i)))
  rw [hprod]
  have htop : Filter.Tendsto (fun N : ℕ => (Finset.range N).product (Finset.range N))
      Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro S
    obtain ⟨a, ha⟩ := (S.image Prod.fst).exists_nat_subset_range
    obtain ⟨b, hb⟩ := (S.image Prod.snd).exists_nat_subset_range
    filter_upwards [Filter.eventually_ge_atTop (max a b)] with N hN z hz
    exact Finset.mem_product.mpr
      ⟨Finset.range_mono ((le_max_left a b).trans hN) (ha (Finset.mem_image_of_mem _ hz)),
        Finset.range_mono ((le_max_right a b).trans hN) (hb (Finset.mem_image_of_mem _ hz))⟩
  refine (hsum.hasSum.comp htop).congr fun N => ?_
  change (∑ z ∈ (Finset.range N).product (Finset.range N), f z) = _
  exact Finset.sum_product (Finset.range N) (Finset.range N) f

/-- Only the real core is truncated. The geometric borders and zero corner
remain exactly those of the original determinant. -/
noncomputable def truncatedBorderedEntry (p : ℝ) (s t : ℤ) (N : ℕ) : ℝ :=
  if 0 ≤ s ∧ 0 ≤ t then truncatedCore p⁻¹ s.toNat t.toNat N
  else borderedEntry p 0 s t

theorem tendsto_truncatedBorderedDeterminant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 1 < p) (rows cols : ι → ℤ) :
    Filter.Tendsto
      (fun N => (Matrix.of fun i j => truncatedBorderedEntry p (rows i) (cols j) N).det)
      Filter.atTop (nhds (Matrix.of fun i j => borderedEntry p (lambertValue p)
          (rows i) (cols j)).det) := by
  have hx (i j : ι) : Filter.Tendsto (fun N => truncatedBorderedEntry p (rows i) (cols j) N)
      Filter.atTop (nhds (borderedEntry p (lambertValue p) (rows i) (cols j))) := by
    by_cases hi : rows i < 0 <;> by_cases hj : cols j < 0
    · simp [truncatedBorderedEntry, borderedEntry, hi, hj, not_le.mpr hi]
    · simp [truncatedBorderedEntry, borderedEntry, hi, hj, not_le.mpr hi]
    · simp [truncatedBorderedEntry, borderedEntry, hi, hj, not_le.mpr hj]
    · simpa [truncatedBorderedEntry, borderedEntry, hi, hj, not_lt.mp hi, not_lt.mp hj] using
        tendsto_truncatedCore hp (rows i).toNat (cols j).toNat
  have hmat : Filter.Tendsto (fun N => Matrix.of fun i j =>
      truncatedBorderedEntry p (rows i) (cols j) N) Filter.atTop
      (nhds (Matrix.of fun i j => borderedEntry p (lambertValue p) (rows i) (cols j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hx i)
  exact (continuous_id.matrix_det.continuousAt.tendsto.comp hmat)

end LambertGap
