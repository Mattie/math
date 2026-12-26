import CutoffLaplace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Finset Filter Set
open scoped Topology

namespace PiClose

noncomputable section

variable {A : Type*}

private theorem cutoff_q_range : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), 0 < q ∧ q < 1 :=
  Ioo_mem_nhdsLT zero_lt_one

theorem cutoffShift_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun q => (1-q)*cutoffShift k q) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  let f (q : ℝ) := (k : ℝ)*q^k / ∑ j ∈ range k, q^j
  have hp : (k : ℝ) ≠ 0 := by positivity
  have hf : ContinuousAt f 1 := by
    unfold f
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simpa using hp
  have h1 : f 1 = 1 := by simp [f, hp]
  have ht : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)) := hf.continuousWithinAt
  rw [h1] at ht
  apply ht.congr'
  filter_upwards [cutoff_q_range] with q hq
  have hg := geom_sum_mul_neg q k
  have hpow : q^k < 1 := pow_lt_one₀ hq.1.le hq.2 hk.ne'
  have hq1 : 1-q ≠ 0 := sub_ne_zero.2 hq.2.ne'
  have hs : (∑ j ∈ range k, q^j) ≠ 0 := by
    intro he
    rw [he, zero_mul] at hg
    linarith
  unfold f cutoffShift
  rw [← hg]
  field_simp

def cutoffBudget (f : A → ℕ) (k : ℕ) (q : ℝ) : ℝ := (1-q)/cutoffScale f k q

theorem cutoffScale_pos [Nonempty A] {f : A → ℕ} {k : ℕ} {q : ℝ}
    (hk : 0 < k) (hq : 0 < q) (hq' : q < 1) (hs : Summable fun i => q^f i) :
    0 < cutoffScale f k q := by
  unfold cutoffScale
  have hZ := cutoffZ_pos hq hs
  have hP := sub_pos.2 (pow_lt_one₀ hq.le hq' hk.ne')
  positivity

private theorem cutoffBudget_tendsto [Nonempty A] (f : A → ℕ) {k : ℕ} (hk : 0 < k)
    (hs : ∀ q : ℝ, 0 < q → q < 1 → Summable (fun i => q^f i)) :
    Tendsto (cutoffBudget f k) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨i⟩ := ‹Nonempty A›
  let b (q : ℝ) := (1-q)^2 / q^(f i+1)
  have hb : ContinuousAt b 1 := by unfold b; fun_prop (disch := simp)
  have h0 : b 1 = 0 := by simp [b]
  have ht : Tendsto b (𝓝[<] (1 : ℝ)) (𝓝 0) := h0 ▸ hb.continuousWithinAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [cutoff_q_range] with q hq
    exact div_nonneg (sub_nonneg.2 hq.2.le) (cutoffScale_pos hk hq.1 hq.2 (hs q hq.1 hq.2)).le
  · filter_upwards [cutoff_q_range] with q hq
    have hqp := hq.1
    have hZ := cutoffZ_pos hqp (hs q hqp hq.2)
    have hZi : q^f i ≤ cutoffZ f q := (hs q hq.1 hq.2).le_tsum i (fun j _ => pow_nonneg hq.1.le (f j))
    have hqk := pow_lt_one₀ hq.1.le hq.2 hk.ne'
    have h1 : 0 < 1-q := sub_pos.2 hq.2
    have he : cutoffBudget f k q = (1-q)^2 * (1-q^k) / (q * cutoffZ f q) := by
      unfold cutoffBudget cutoffScale
      field_simp [h1.ne', (sub_pos.2 hqk).ne']
    rw [he]
    unfold b
    rw [show q^(f i+1) = q*q^f i by rw [pow_succ, mul_comm]]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hx : (1-q^k)*q^f i ≤ cutoffZ f q := by
      exact (mul_le_of_le_one_left (pow_nonneg hqp.le _) (by linarith [pow_nonneg hq.1.le k])).trans hZi
    nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ (1-q)^2*q by positivity)]

private theorem cutoff_cost_nonneg {f : A → ℕ} {W : A → ℝ} (hW : ∀ i, 0 ≤ W i)
    (k n : ℕ) : 0 ≤ cutoffCost f W k n := tsum_nonneg fun p => by
  split
  · exact add_nonneg (hW _) (by positivity)
  · rfl

private theorem cutoff_den_nonneg (f : A → ℕ) (k n : ℕ) : 0 ≤ cutoffDen f k n := by
  unfold cutoffDen cutoffCount
  exact mul_nonneg (by positivity) (tsum_nonneg fun p => by split <;> norm_num)

private theorem cutoff_bound_after_head [Nonempty A] {f : A → ℕ} {W : A → ℝ}
    {k : ℕ} {q L : ℝ} {N : ℕ}
    (hq : 0 < q) (hq' : q < 1) (hk : 0 < k) (hL : 0 ≤ L) (hW : ∀ i, 0 ≤ W i)
    (hZ : Summable fun i => q^f i) (hM : Summable fun i => W i * q^f i)
    (hF : Summable fun i => (f i : ℝ)*q^f i)
    (hlarge : ∀ n ≥ N, L * cutoffDen f k n ≤ cutoffCost f W k n) :
    L * (1 + (1-q)*cutoffMoment f (fun i => f i) q + (1-q)*cutoffShift k q -
        cutoffBudget f k q * (∑ n ∈ range N, cutoffDen f k n)) ≤
      (1-q)*cutoffMoment f W q + (1-q)*cutoffShift k q := by
  classical
  obtain ⟨hs, hcost⟩ := cutoff_cost_laplace hq hq' hk hW hZ hM
  obtain ⟨hd, hden⟩ := cutoff_den_laplace hq hq' hk hZ hF
  let g (n : ℕ) := q^n * cutoffDen f k n
  let u (n : ℕ) := if n < N then g n else 0
  let v (n : ℕ) := if N ≤ n then L * g n else 0
  have hgn (n : ℕ) : 0 ≤ g n := mul_nonneg (by positivity) (cutoff_den_nonneg f k n)
  have hsu : Summable u := hd.of_nonneg_of_le
    (fun n => by dsimp [u]; split; exact hgn n; rfl)
    (fun n => by change u n ≤ g n; dsimp [u]; split; rfl; exact hgn n)
  have hsv : Summable v := (hd.mul_left L).of_nonneg_of_le
    (fun n => by dsimp [v]; split; exact mul_nonneg hL (hgn n); rfl)
    (fun n => by change v n ≤ L*g n; dsimp [v]; split; rfl; exact mul_nonneg hL (hgn n))
  have huv (n : ℕ) : L*u n + v n = L*g n := by
    by_cases hn : n < N <;> simp [u, v, hn, Nat.not_le_of_gt, Nat.le_of_not_gt]
  have hvsum : (∑' n, v n) = L*((∑' n, g n) - (∑' n, u n)) := by
    have h := (hsu.mul_left L).tsum_add hsv
    simp_rw [huv] at h
    rw [tsum_mul_left, tsum_mul_left] at h
    linarith
  have hu' : (∑' n, u n) ≤ ∑ n ∈ range N, cutoffDen f k n := by
    rw [tsum_eq_sum (s := range N) (fun n hn => by simp [u, show ¬ n < N from fun h => hn (mem_range.2 h)])]
    apply sum_le_sum
    intro n hn
    simpa [u, mem_range.1 hn] using
      mul_le_of_le_one_left (cutoff_den_nonneg f k n) (pow_le_one₀ hq.le hq'.le)
  have hle := hsv.tsum_le_tsum (fun n => by
    by_cases hn : N ≤ n
    · simpa [v, hn, g, mul_left_comm] using
        mul_le_mul_of_nonneg_left (hlarge n hn) (pow_nonneg hq.le n)
    · simpa [v, hn] using mul_nonneg (pow_nonneg hq.le n) (cutoff_cost_nonneg hW k n)) hs
  rw [hvsum, hcost] at hle
  have hnumer : L * ((∑' n, g n) - ∑ n ∈ range N, cutoffDen f k n) ≤
      cutoffScale f k q * (cutoffMoment f W q + cutoffShift k q) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hu' _) hL).trans hle
  change L * ((∑' n, q^n * cutoffDen f k n) - ∑ n ∈ range N, cutoffDen f k n) ≤ _ at hnumer
  rw [hden] at hnumer
  have hS := cutoffScale_pos hk hq hq' hZ
  have hnorm := mul_le_mul_of_nonneg_left hnumer (show 0 ≤ cutoffBudget f k q by
    unfold cutoffBudget; positivity)
  have he : cutoffBudget f k q * cutoffScale f k q = 1-q := by
    unfold cutoffBudget
    exact div_mul_cancel₀ _ hS.ne'
  rw [mul_left_comm (cutoffBudget f k q) L, mul_sub, ← mul_assoc, he, ← mul_assoc, he] at hnorm
  have h1 : (1-q)*(1-q)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.2 hq'.ne')
  rw [mul_add, mul_add, h1, mul_add] at hnorm
  exact hnorm

/-- The lattice averages force arbitrarily large cutoffs with the
advertised degree bound, up to any positive finite allowance. -/
theorem cutoff_cofinal_degree [Nonempty A] {f : A → ℕ} {W : A → ℝ} {G : ℕ → ℝ}
    {k : ℕ} {m C ε : ℝ}
    (hk : 0 < k) (hm : 0 ≤ m) (hC : 0 ≤ C) (hε : 0 < ε)
    (hW : ∀ i, 0 ≤ W i)
    (hZ : ∀ q : ℝ, 0 < q → q < 1 → Summable (fun i => q^f i))
    (hWF : ∀ q : ℝ, 0 < q → q < 1 →
      Summable (fun i => W i*q^f i) ∧ Summable (fun i => (f i : ℝ)*q^f i))
    (hF : Tendsto (fun q => (1-q)*cutoffMoment f (fun i => f i) q) (𝓝[<] (1 : ℝ)) (𝓝 m))
    (hM : ∀ δ > 0, ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), (1-q)*cutoffMoment f W q ≤ C+δ)
    (htrial : ∀ n, cutoffDen f k n * G n ≤ cutoffCost f W k n) :
    ∃ᶠ n : ℕ in atTop, G n ≤ (1+C)/(m+2)+ε := by
  classical
  let L := (1+C)/(m+2)+ε
  have hmp : 0 < m+2 := by linarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  by_contra hbad
  obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hbad)
  let B := ∑ n ∈ range N, cutoffDen f k n
  let δ := ε*(m+2)/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht := cutoffShift_tendsto hk
  have hb := (cutoffBudget_tendsto f hk hZ).mul_const B
  have hleft := (((tendsto_const_nhds (x := (1 : ℝ))).add hF).add ht).sub hb |>.const_mul L
  have hright := (tendsto_const_nhds (x := C+δ)).add ht
  have hle : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ),
      L * (1 + (1-q)*cutoffMoment f (fun i => f i) q + (1-q)*cutoffShift k q -
          cutoffBudget f k q*B) ≤ C+δ+(1-q)*cutoffShift k q := by
    filter_upwards [cutoff_q_range, hM δ hδ] with q hq hw
    have hs := hWF q hq.1 hq.2
    have hh (n : ℕ) (hn : N ≤ n) : L * cutoffDen f k n ≤ cutoffCost f W k n := by
      have hLn : L ≤ G n := le_of_lt (lt_of_not_ge (hN n hn))
      exact (mul_le_mul_of_nonneg_right hLn (cutoff_den_nonneg f k n)).trans
        (by simpa [mul_comm] using htrial n)
    exact (cutoff_bound_after_head hq.1 hq.2 hk hL hW (hZ q hq.1 hq.2) hs.1 hs.2 hh).trans
      (add_le_add_left hw _)
  have hlim := le_of_tendsto_of_tendsto hleft hright hle
  simp only [zero_mul, sub_zero] at hlim
  have he : L*(1+m+1) = 1+C+ε*(m+2) := by
    dsimp [L]
    rw [show 1+m+1 = m+2 by ring, add_mul, div_mul_cancel₀ _ hmp.ne']
  rw [he] at hlim
  dsimp [δ] at hlim
  nlinarith only [hlim, mul_pos hε hmp]

end

end PiClose

#print axioms PiClose.cutoff_cofinal_degree
