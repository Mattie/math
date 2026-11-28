import SmallDivisors.TailBasic
import OAI.NumberTheory.PiExponent.Analysis.DyadicSpacing
import Mathlib.Analysis.PSeries

namespace SmallDivisors

open Finset OAI.PiExponent
open scoped BigOperators

/-- A separated positive set has a uniformly bounded inverse-power sum for `u > 1`,
after scaling by the separation. -/
private theorem sum_separated_rpow {ι : Type*} (rows : Finset ι) (x : ι → ℝ)
    {d u : ℝ} (hd : 0 < d) (hu : 1 < u)
    (hmin : ∀ i ∈ rows, d ≤ x i)
    (hsep : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → d ≤ |x i - x j|) :
    ∑ i ∈ rows, (x i) ^ (-u) ≤
      d ^ (-u) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-u) := by
  classical
  let a := rows.image x
  let e := a.orderEmbOfFin rfl
  have hinj : Set.InjOn x (rows : Set ι) := by
    intro i hi j hj hij
    by_contra h
    have hs := hsep i hi j hj h
    rw [hij, sub_self, abs_zero] at hs
    linarith
  have hemin : ∀ i, d ≤ e i := by
    intro i
    obtain ⟨j, hj, he⟩ := mem_image.mp (a.orderEmbOfFin_mem rfl i)
    exact he ▸ hmin j hj
  have hestep : ∀ i j, i < j → d ≤ e j - e i := by
    intro i j hij
    have hlt : e i < e j := e.strictMono hij
    obtain ⟨k, hk, hki⟩ := mem_image.mp (a.orderEmbOfFin_mem rfl i)
    obtain ⟨l, hl, hlj⟩ := mem_image.mp (a.orderEmbOfFin_mem rfl j)
    have hkl : l ≠ k := by
      rintro rfl
      exact hlt.ne (hki.symm.trans hlj)
    have hdist : d ≤ |e j - e i| := by
      simpa only [hki, hlj] using hsep l hl k hk hkl
    rwa [abs_of_pos (sub_pos.mpr hlt)] at hdist
  have hlow := FiniteSpacing.lower_bound_of_spacing e hemin hestep
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-u)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -u < -1))
  calc
    _ = ∑ y ∈ a, y ^ (-u) := (sum_image hinj).symm
    _ = ∑ i : Fin a.card, (e i) ^ (-u) := by
      conv_lhs => rw [← a.image_orderEmbOfFin_univ rfl]
      exact sum_image e.injective.injOn
    _ ≤ ∑ i : Fin a.card, (((i.val : ℝ) + 1) * d) ^ (-u) := by
      apply sum_le_sum
      intro i _
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (hlow i) (by linarith)
    _ = d ^ (-u) * ∑ k ∈ range a.card, ((k : ℝ) + 1) ^ (-u) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 1) ^ (-u)), mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Real.mul_rpow (by positivity) hd.le, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun _ _ =>
      Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hd.le _)

/-- Uniform power bound on a dyadic block, using the signed centered residues
on each side of the nearest integer. -/
private theorem upper_block {α : ℝ} (hα : HasPowerLowerBound α) (β : ℚ)
    {s t u δ : ℝ} (hs : 0 < s) (ht : t ≤ u) (hu : 1 < u) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ K : ℕ, 0 < K →
      (∑ q ∈ Ico K (2 * K), distanceTerm α β s t q) ≤
        A * (K : ℝ) ^ ((1 + δ) * u - s) := by
  classical
  obtain ⟨a, ha, hhom⟩ := hα δ hδ
  obtain ⟨b, hb, hshift⟩ := shifted_distance_lower hα β hδ
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  let B := 1 + ∑' n : ℕ, ((n : ℝ) + 1) ^ (-u)
  have hζ : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-u) :=
    tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hB : 0 < B := by dsimp [B]; linarith
  let c₂ := c * (2 : ℝ) ^ (-1 - δ)
  have hc₂ : 0 < c₂ := mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨2 * c₂ ^ (-u) * B, by positivity, ?_⟩
  intro K hK
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  let rows := Ico K (2 * K)
  let arg := fun q : ℕ => (q : ℝ) * α - (β : ℝ)
  let res := fun q => arg q - (round (arg q) : ℝ)
  let d := c * (2 * (K : ℝ)) ^ (-1 - δ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hscale {n : ℕ} (hn : 0 < n) (hnK : n ≤ 2 * K) :
      (2 * (K : ℝ)) ^ (-1 - δ) ≤ (n : ℝ) ^ (-1 - δ) := by
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by exact_mod_cast hnK)
      (by linarith)
  have hmin (q : ℕ) (hq : q ∈ rows) : d ≤ integerDistance (arg q) := by
    obtain ⟨hKq, hqK⟩ := mem_Ico.mp hq
    exact (mul_le_mul (min_le_right a b) (hscale (hK.trans_le hKq) hqK.le)
      (by positivity) hb.le).trans (hshift q (hK.trans_le hKq))
  have hsep_lt (q r : ℕ) (_hq : q ∈ rows) (hr : r ∈ rows) (hqr : q < r) :
      d ≤ |res r - res q| := by
    obtain ⟨_, hrK⟩ := mem_Ico.mp hr
    have hdiff : 0 < r - q := Nat.sub_pos_of_lt hqr
    have h := integerDistance_sub_le (arg r) (arg q)
    have heq : arg r - arg q = ((r - q : ℕ) : ℝ) * α := by
      dsimp [arg]
      rw [Nat.cast_sub hqr.le]
      ring
    rw [heq] at h
    exact ((mul_le_mul (min_le_left a b) (hscale hdiff (by omega))
      (by positivity) ha.le).trans (hhom _ hdiff)).trans h
  have hsep (q : ℕ) (hq : q ∈ rows) (r : ℕ) (hr : r ∈ rows) (hne : q ≠ r) :
      d ≤ |res q - res r| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_sub_comm]; exact hsep_lt q r hq hr h
    · exact hsep_lt r q hr hq h
  have hpos := sum_separated_rpow (rows.filter fun q => 0 ≤ res q)
    (fun q => integerDistance (arg q)) hd hu
    (fun q hq => hmin q (mem_filter.mp hq).1) (by
      intro q hq r hr hne
      change d ≤ abs (abs (res q) - abs (res r))
      rw [abs_of_nonneg (mem_filter.mp hq).2, abs_of_nonneg (mem_filter.mp hr).2]
      exact hsep q (mem_filter.mp hq).1 r (mem_filter.mp hr).1 hne)
  have hneg := sum_separated_rpow (rows.filter fun q => ¬ 0 ≤ res q)
    (fun q => integerDistance (arg q)) hd hu
    (fun q hq => hmin q (mem_filter.mp hq).1) (by
      intro q hq r hr hne
      change d ≤ abs (abs (res q) - abs (res r))
      rw [abs_of_neg (lt_of_not_ge (mem_filter.mp hq).2),
        abs_of_neg (lt_of_not_ge (mem_filter.mp hr).2), neg_sub_neg, abs_sub_comm]
      exact hsep q (mem_filter.mp hq).1 r (mem_filter.mp hr).1 hne)
  have htot : (∑ q ∈ rows, (integerDistance (arg q)) ^ (-u)) ≤ 2 * d ^ (-u) * B := by
    rw [← sum_filter_add_sum_filter_not rows (fun q => 0 ≤ res q)]
    dsimp [B]
    nlinarith [add_le_add hpos hneg, Real.rpow_nonneg hd.le (-u)]
  have hdeq : d = c₂ * (K : ℝ) ^ (-1 - δ) := by
    dsimp [d, c₂]
    rw [Real.mul_rpow (by norm_num) hKR.le, mul_assoc]
  calc
    (∑ q ∈ rows, distanceTerm α β s t q) ≤
        ∑ q ∈ rows, (K : ℝ) ^ (-s) * (integerDistance (arg q)) ^ (-u) := by
      apply sum_le_sum
      intro q hq
      have hKq : K ≤ q := (mem_Ico.mp hq).1
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hKR (by exact_mod_cast hKq) (by linarith))
        (Real.rpow_le_rpow_of_exponent_ge (hd.trans_le (hmin q hq))
          ((integerDistance_le_half _).trans (by norm_num)) (by linarith))
        (Real.rpow_nonneg (integerDistance_nonneg _) _) (Real.rpow_nonneg hKR.le _)
    _ ≤ (K : ℝ) ^ (-s) * (2 * d ^ (-u) * B) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hKR.le _)
    _ = _ := by
      rw [hdeq, Real.mul_rpow hc₂.le (Real.rpow_nonneg hKR.le _),
        ← Real.rpow_mul hKR.le]
      rw [show (1 + δ) * u - s = -s + (-1 - δ) * (-u) by ring, Real.rpow_add hKR]
      ring


private theorem upper_scaled_dyadic_sum (f : ℕ → ℝ) (N k : ℕ) :
    ∑ q ∈ Ico N (2 ^ k * N), f q =
      ∑ j ∈ range k, ∑ q ∈ Ico (2 ^ j * N) (2 ^ (j + 1) * N), f q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hN : N ≤ 2 ^ k * N := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      nlinarith
    have hstep : 2 ^ k * N ≤ 2 ^ (k + 1) * N :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    rw [sum_range_succ, ← ih]
    exact (sum_Ico_consecutive f hN hstep).symm

private theorem upper_from_blocks {f : ℕ → ℝ} {A v : ℝ} (hA : 0 < A)
    (hv : v < 0) (hf : ∀ n, 0 ≤ f n)
    (hb : ∀ K : ℕ, 0 < K → (∑ q ∈ Ico K (2 * K), f q) ≤ A * (K : ℝ) ^ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      Summable (fun k : ℕ => f (N + k)) ∧
      (∑' k : ℕ, f (N + k)) ≤ C * (N : ℝ) ^ v := by
  let r := (2 : ℝ) ^ v
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hv
  refine ⟨A / (1-r), div_pos hA (sub_pos.mpr hr1), ?_⟩
  intro N hN
  let M := A * (N : ℝ) ^ v
  have hM : 0 ≤ M := mul_nonneg hA.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hg := (summable_geometric_of_lt_one hr.le hr1).mul_left M
  have hp (k : ℕ) : (((2 : ℝ) ^ k) ^ v) = r ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hsum (n : ℕ) :
      (∑ k ∈ range n, f (N+k)) ≤ A / (1 - r) * (N : ℝ) ^ v := by
    have hbig : N + n ≤ 2 ^ (n + 1) * N := by
      have hpow : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le
      nlinarith
    calc
      _ = ∑ q ∈ Ico N (N + n), f q := by rw [sum_Ico_eq_sum_range]; simp
      _ ≤ ∑ q ∈ Ico N (2 ^ (n + 1) * N), f q :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hbig) (fun q _ _ => hf q)
      _ = _ := upper_scaled_dyadic_sum f N (n + 1)
      _ ≤ ∑ j ∈ range (n + 1), M * r ^ j := by
        apply sum_le_sum
        intro j _
        have h := hb (2 ^ j * N) (Nat.mul_pos (by positivity) hN)
        rw [show 2 * (2 ^ j * N) = 2 ^ (j+1) * N by ring] at h
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg N), hp] at h
        exact h.trans_eq (by dsimp [M]; ring)
      _ ≤ ∑' j : ℕ, M * r ^ j := hg.sum_le_tsum _ (fun j _ => mul_nonneg hM (pow_nonneg hr.le _))
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr.le hr1]; dsimp [M]; ring
  exact ⟨summable_of_sum_range_le (fun k => hf _) hsum,
    Real.tsum_le_of_sum_range_le (fun k => hf _) hsum⟩

/-- The upper half of the rationally shifted small-divisor tail law.
The constant is uniform in the starting index. -/
theorem distanceTail_upper {α : ℝ} (hα : HasPowerLowerBound α) (β : ℚ)
    {s t : ℝ} (hs : max 1 t < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      Summable (fun k : ℕ => distanceTerm α β s t (N+k)) ∧
      (∑' k : ℕ, distanceTerm α β s t (N+k)) ≤ C * (N : ℝ) ^ (max 1 t - s + ε) := by
  let m := max 1 t
  let e := min ε (s - m) / 2
  have hm : 1 ≤ m := le_max_left _ _
  have he : 0 < e := half_pos (lt_min hε (sub_pos.mpr hs))
  have heε : e ≤ ε := by
    dsimp [e]
    linarith [min_le_left ε (s-m)]
  have hes : m - s + e < 0 := by
    dsimp [e]
    have hms : m < s := hs
    linarith [min_le_right ε (s-m)]
  let u := m + e / 2
  have hu : 1 < u := by dsimp [u]; linarith
  let δ := (e / 2) / u
  have hu0 : 0 < u := by linarith
  have hδ : 0 < δ := div_pos (half_pos he) hu0
  have huδ : (1 + δ) * u - s = m - s + e := by
    dsimp only [δ]
    rw [add_mul, div_mul_cancel₀ _ hu0.ne']
    dsimp [u]
    ring
  obtain ⟨A, hA, hblock⟩ := upper_block hα β (s := s) (t := t)
    (by linarith [show m < s from hs]) (by dsimp [u]; linarith [show t ≤ m from le_max_right _ _]) hu hδ
  rw [huδ] at hblock
  obtain ⟨C, hC, hb⟩ := upper_from_blocks hA hes (distanceTerm_nonneg α β s t) hblock
  refine ⟨C, hC, fun N hN => ⟨(hb N hN).1, (hb N hN).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ N from hN)) (by change m - s + e ≤ m - s + ε; linarith)) hC.le

theorem distanceTerm_summable {α : ℝ} (hα : HasPowerLowerBound α) (β : ℚ)
    {s t : ℝ} (hs : max 1 t < s) : Summable (distanceTerm α β s t) := by
  obtain ⟨_, _, hb⟩ := distanceTail_upper hα β hs (ε := 1) one_pos
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.add_comm 1] using (hb 1 Nat.one_pos).1

end SmallDivisors

