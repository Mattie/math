import CutoffGeometric
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Push

open Finset Filter
open scoped Topology

namespace PiClose

noncomputable section

variable {A : Type*}

def cutoffZ (f : A → ℕ) (q : ℝ) : ℝ := ∑' i, q^(f i)

def cutoffMoment (f : A → ℕ) (g : A → ℝ) (q : ℝ) : ℝ :=
  (∑' i, g i * q^(f i)) / cutoffZ f q

def cutoffOffset (f : A → ℕ) (k : ℕ) (p : A × ℕ) : ℕ := f p.1 + k*p.2

def cutoffCount (f : A → ℕ) (k n : ℕ) : ℝ :=
  ∑' p : A × ℕ, if cutoffOffset f k p < n then 1 else 0

def cutoffCost (f : A → ℕ) (W : A → ℝ) (k n : ℕ) : ℝ :=
  ∑' p : A × ℕ, if cutoffOffset f k p < n then W p.1 + (k : ℝ)*p.2 else 0

def cutoffDen (f : A → ℕ) (k n : ℕ) : ℝ := (n : ℝ) * cutoffCount f k n

def cutoffShift (k : ℕ) (q : ℝ) : ℝ := (k : ℝ)*q^k/(1-q^k)

def cutoffScale (f : A → ℕ) (k : ℕ) (q : ℝ) : ℝ :=
  q / (1-q) / (1-q^k) * cutoffZ f q

theorem cutoffZ_pos [Nonempty A] {f : A → ℕ} {q : ℝ} (hq : 0 < q)
    (hs : Summable fun i => q^(f i)) : 0 < cutoffZ f q := by
  obtain ⟨i⟩ := ‹Nonempty A›
  exact (pow_pos hq _).trans_le (hs.le_tsum i (fun _ _ => by positivity))

private theorem cutoff_pair_linear {f : A → ℕ} {g : A → ℝ} {q c : ℝ} {k : ℕ}
    (hq : 0 < q) (hq' : q < 1) (hk : 0 < k) (hg : ∀ i, 0 ≤ g i) (hc : 0 ≤ c)
    (hZ : Summable fun i => q^f i) (hM : Summable fun i => g i * q^f i) :
    Summable (fun p : A × ℕ => (g p.1+c*p.2)*q^(cutoffOffset f k p)) ∧
      (∑' p : A × ℕ, (g p.1+c*p.2)*q^(cutoffOffset f k p)) =
        (1-q^k)⁻¹ * (∑' i, g i*q^f i) +
          (c*q^k/(1-q^k)^2) * cutoffZ f q := by
  let Q := q^k
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQ' : Q < 1 := pow_lt_one₀ hq.le hq' hk.ne'
  have hn : ‖Q‖ < 1 := by simpa [Real.norm_of_nonneg hQ.le] using hQ'
  have hG := summable_geometric_of_norm_lt_one hn
  have hJ := (hasSum_coe_mul_geometric_of_norm_lt_one' hn).summable
  let b (i : A) (j : ℕ) := (g i+c*j)*q^(cutoffOffset f k (i,j))
  have hb (i : A) (j : ℕ) : b i j =
      (g i*q^f i)*Q^j + (c*q^f i)*(j*Q^j) := by
    dsimp [b, cutoffOffset, Q]
    rw [pow_add, pow_mul]
    ring
  have hrow (i : A) : Summable (b i) := by
    change Summable (fun j => b i j)
    simp_rw [hb]
    exact (hG.mul_left _).add (hJ.mul_left _)
  have hval (i : A) : (∑' j, b i j) =
      (1-Q)⁻¹ * (g i*q^f i) + (c*Q/(1-Q)^2)*q^f i := by
    simp_rw [hb]
    rw [(hG.mul_left _).tsum_add (hJ.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_norm_lt_one hn, tsum_coe_mul_geometric_of_norm_lt_one hn]
    ring
  have hR : Summable (fun i => ∑' j, b i j) := by
    simp_rw [hval]
    exact (hM.mul_left _).add (hZ.mul_left _)
  have hbN (p : A × ℕ) : 0 ≤ b p.1 p.2 := by
    dsimp [b]
    exact mul_nonneg (add_nonneg (hg _) (by positivity)) (by positivity)
  have hP : Summable (Function.uncurry b) :=
    (summable_prod_of_nonneg hbN).2 ⟨hrow, hR⟩
  constructor
  · exact hP
  · change (∑' p : A × ℕ, Function.uncurry b p) = _
    rw [hP.tsum_prod]
    change (∑' i, ∑' j, b i j) = _
    simp_rw [hval]
    rw [(hM.mul_left _).tsum_add (hZ.mul_left _), tsum_mul_left, tsum_mul_left]
    rfl

private theorem cutoff_swap {B : Type*} {s : ℕ → B → ℝ} (hs : ∀ n b, 0 ≤ s n b)
    (hrow : ∀ b, Summable (fun n => s n b)) (hcol : Summable (fun b => ∑' n, s n b)) :
    Summable (fun n => ∑' b, s n b) ∧
      (∑' n, ∑' b, s n b) = ∑' b, ∑' n, s n b := by
  let t (b : B) (n : ℕ) := s n b
  have hP : Summable (Function.uncurry t) := (summable_prod_of_nonneg
    (fun p => hs p.2 p.1)).2 ⟨hrow, hcol⟩
  have hc : Summable (Function.uncurry s) := (Equiv.prodComm _ _).summable_iff.mpr hP
  exact ⟨((summable_prod_of_nonneg (fun p => hs p.1 p.2)).1 hc).2, hc.tsum_comm.symm⟩

theorem cutoff_cost_laplace [Nonempty A] {f : A → ℕ} {W : A → ℝ} {q : ℝ} {k : ℕ}
    (hq : 0 < q) (hq' : q < 1) (hk : 0 < k) (hW : ∀ i, 0 ≤ W i)
    (hZ : Summable fun i => q^f i) (hM : Summable fun i => W i * q^f i) :
    Summable (fun n : ℕ => q^n * cutoffCost f W k n) ∧
      (∑' n : ℕ, q^n * cutoffCost f W k n) =
        cutoffScale f k q * (cutoffMoment f W q + cutoffShift k q) := by
  let s (n : ℕ) (p : A × ℕ) :=
    if cutoffOffset f k p < n then (W p.1+(k : ℝ)*p.2)*q^n else 0
  have hrow (p : A × ℕ) : Summable (fun n => s n p) := by
    have h := ((cutoff_geom_tail hq.le hq' (cutoffOffset f k p+1)).1).mul_left (W p.1+(k : ℝ)*p.2)
    simpa only [s, Nat.succ_le_iff, mul_ite, mul_zero] using h
  have hv (p : A × ℕ) : (∑' n, s n p) =
      (q/(1-q))*((W p.1+(k : ℝ)*p.2)*q^(cutoffOffset f k p)) := by
    have h := (cutoff_geom_tail hq.le hq' (cutoffOffset f k p+1)).2
    have he (n : ℕ) : s n p = (W p.1+(k : ℝ)*p.2) *
        (if cutoffOffset f k p+1 ≤ n then q^n else 0) := by
      simp [s, mul_ite]
    simp_rw [he]
    rw [tsum_mul_left, h, pow_succ]
    ring
  obtain ⟨hp, hp'⟩ := cutoff_pair_linear hq hq' hk hW (by positivity : 0 ≤ (k : ℝ)) hZ hM
  obtain ⟨hs, hs'⟩ := cutoff_swap (s := s)
    (fun n p => by
      dsimp [s]
      split
      · exact mul_nonneg (add_nonneg (hW _) (by positivity)) (by positivity)
      · rfl) hrow
    (by simp_rw [hv]; exact hp.mul_left _)
  have hsval (n : ℕ) : (∑' p, s n p) = q^n * cutoffCost f W k n := by
    unfold cutoffCost
    rw [← tsum_mul_left]
    exact tsum_congr fun p => by dsimp [s]; split <;> simp [mul_comm]
  simp_rw [hsval] at hs hs'
  refine ⟨hs, hs'.trans ?_⟩
  simp_rw [hv]
  rw [tsum_mul_left, hp']
  have hz := cutoffZ_pos hq hZ
  have hqk : 1 - q^k ≠ 0 := sub_ne_zero.2 (pow_lt_one₀ hq.le hq' hk.ne').ne'
  unfold cutoffScale cutoffMoment cutoffShift
  field_simp

theorem cutoff_den_laplace [Nonempty A] {f : A → ℕ} {q : ℝ} {k : ℕ}
    (hq : 0 < q) (hq' : q < 1) (hk : 0 < k)
    (hZ : Summable fun i => q^f i) (hF : Summable fun i => (f i : ℝ)*q^f i) :
    Summable (fun n : ℕ => q^n * cutoffDen f k n) ∧
      (∑' n : ℕ, q^n * cutoffDen f k n) =
        cutoffScale f k q * ((1-q)⁻¹ + cutoffMoment f (fun i => f i) q + cutoffShift k q) := by
  let s (n : ℕ) (p : A × ℕ) := if cutoffOffset f k p < n then (n : ℝ)*q^n else 0
  have hrow (p : A × ℕ) : Summable (fun n => s n p) := by
    simpa only [s, Nat.succ_le_iff] using
      (cutoff_geom_first_tail hq.le hq' (cutoffOffset f k p+1)).1
  let g (i : A) := (f i : ℝ) + (1-q)⁻¹
  have hv (p : A × ℕ) : (∑' n, s n p) =
      (q/(1-q))*((g p.1+(k : ℝ)*p.2)*q^(cutoffOffset f k p)) := by
    have h := (cutoff_geom_first_tail hq.le hq' (cutoffOffset f k p+1)).2
    simp_rw [s, ← Nat.succ_le_iff, h, pow_succ]
    push_cast
    unfold g
    rw [show ((cutoffOffset f k p : ℕ) : ℝ) = (f p.1 : ℝ) + k*p.2 by simp [cutoffOffset]]
    field_simp [show 1-q ≠ 0 by linarith]
    ring
  have hg : ∀ i, 0 ≤ g i := fun i => by dsimp [g]; positivity
  have hM : Summable (fun i => g i*q^f i) := by
    simp_rw [g, add_mul]
    exact hF.add (hZ.mul_left _)
  obtain ⟨hp, hp'⟩ := cutoff_pair_linear hq hq' hk hg (by positivity : 0 ≤ (k : ℝ)) hZ hM
  obtain ⟨hs, hs'⟩ := cutoff_swap (s := s)
    (fun n p => by
      dsimp [s]
      split
      · positivity
      · rfl) hrow
    (by simp_rw [hv]; exact hp.mul_left _)
  have hsval (n : ℕ) : (∑' p, s n p) = q^n * cutoffDen f k n := by
    unfold cutoffDen cutoffCount
    rw [← mul_assoc, ← tsum_mul_left]
    exact tsum_congr fun p => by dsimp [s]; split <;> simp [mul_comm]
  simp_rw [hsval] at hs hs'
  refine ⟨hs, hs'.trans ?_⟩
  simp_rw [hv]
  rw [tsum_mul_left, hp']
  have hMg : (∑' i, g i*q^f i) = (∑' i, (f i : ℝ)*q^f i) + (1-q)⁻¹ * cutoffZ f q := by
    simp_rw [g, add_mul]
    rw [hF.tsum_add (hZ.mul_left _), tsum_mul_left]
    rfl
  rw [hMg]
  have hz := cutoffZ_pos hq hZ
  have hqk : 1 - q^k ≠ 0 := sub_ne_zero.2 (pow_lt_one₀ hq.le hq' hk.ne').ne'
  unfold cutoffScale cutoffMoment cutoffShift
  field_simp
  ring

end

end PiClose

#print axioms PiClose.cutoff_cost_laplace
#print axioms PiClose.cutoff_den_laplace
