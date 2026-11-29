import SmallDivisors.TailBasic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Coprime.Lemmas

namespace SmallDivisors

open OAI.PiExponent

/-- The multiples of a reduced rational form a complete mesh modulo one. -/
private theorem rational_grid (r : ℚ) (x : ℝ) :
    ∃ k : ℕ, k < r.den ∧ ∃ j : ℤ, |(k : ℝ) * r - x - j| ≤ 1 / (2 * r.den) := by
  let q : ℤ := r.den
  have hq : 0 < q := Int.natCast_pos.mpr r.den_pos
  have hqR : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  let m := round ((r.den : ℝ) * x)
  obtain ⟨u, v, huv⟩ := r.isCoprime_num_den
  let a := (u * m) % q
  let b := (u * m) / q
  have ha : 0 ≤ a := Int.emod_nonneg _ hq.ne'
  have hb : a < q := Int.emod_lt_of_pos _ hq
  have hab : a + q * b = u * m := Int.emod_add_mul_ediv _ _
  let j := -(b * r.num + v * m)
  have heq : a * r.num - j * q = m := by
    dsimp [j]
    change u * r.num + v * q = 1 at huv
    linear_combination r.num * hab + m * huv
  refine ⟨a.toNat, ?_, j, ?_⟩
  · exact_mod_cast (show (a.toNat : ℤ) < (r.den : ℤ) by simpa [Int.toNat_of_nonneg ha] using hb)
  have heqR : (a.toNat : ℝ) * r.num - (j : ℝ) * r.den = m := by
    exact_mod_cast (show (a.toNat : ℤ) * r.num - j * r.den = m by
      simpa [Int.toNat_of_nonneg ha] using heq)
  have he : (a.toNat : ℝ) * r - x - j = ((m : ℝ) - (r.den : ℝ) * x) / r.den := by
    rw [Rat.cast_def]
    apply (eq_div_iff hqR.ne').2
    field_simp [hqR.ne']
    nlinarith [heqR]
  rw [he, abs_div, abs_of_pos hqR, abs_sub_comm]
  calc
    _ ≤ (1 / 2) / (r.den : ℝ) := div_le_div_of_nonneg_right (abs_sub_round _) hqR.le
    _ = _ := by ring

/-- A Dirichlet approximant of denominator q gives a close visit in every block of q terms. -/
private theorem nearby_in_block (α β : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ r : ℚ, r.den ≤ N ∧ integerDistance ((r.den : ℝ) * α) ≤ 1 / N ∧
      ∃ k : ℕ, k < r.den ∧ integerDistance (((N + k : ℕ) : ℝ) * α - β) ≤ 2 / r.den := by
  obtain ⟨r, hr, hrN⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  have hq : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hprod : |α - r| * ((N : ℝ) * r.den) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity)).1 hr
    nlinarith [mul_nonneg (abs_nonneg (α - (r : ℝ))) hq.le]
  refine ⟨r, hrN, ?_, ?_⟩
  · calc
      _ ≤ |(r.den : ℝ) * α - r.num| := integerDistance_le _ _
      _ = |(α - (r : ℝ)) * r.den| := by
        congr 1
        rw [Rat.cast_def]
        field_simp
      _ = |α - (r : ℝ)| * r.den := by rw [abs_mul, abs_of_pos hq]
      _ ≤ _ := (le_div_iff₀ hNR).2 (by nlinarith)
  · obtain ⟨k, hk, j, hj⟩ := rational_grid r (β - (N : ℝ) * α)
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast (hk.le.trans hrN)
    have hkR : (0 : ℝ) ≤ k := by positivity
    have he : |(k : ℝ) * (α - r)| ≤ 1 / r.den := by
      rw [abs_mul, abs_of_nonneg hkR]
      apply (le_div_iff₀ hq).2
      nlinarith [mul_le_mul_of_nonneg_right hkN (mul_nonneg (abs_nonneg (α - (r : ℝ))) hq.le)]
    refine ⟨k, hk, (integerDistance_le _ j).trans ?_⟩
    have hsum := abs_add_le ((k : ℝ) * (α - r))
      ((k : ℝ) * r - (β - (N : ℝ) * α) - j)
    rw [Nat.cast_add]
    calc
      _ = |(k : ℝ) * (α - r) + ((k : ℝ) * r - (β - (N : ℝ) * α) - j)| := by ring_nf
      _ ≤ _ := hsum
      _ ≤ 1 / r.den + 1 / (2 * r.den) := add_le_add he hj
      _ ≤ _ := by field_simp [hq.ne']; norm_num

/-- A large Dirichlet denominator follows by comparing the two estimates for its error. -/
private theorem denominator_lower {c η : ℝ} (hη : 0 < η) {q N : ℕ}
    (hq : 0 < q) (hN : 0 < N) (hqN : q ≤ N)
    (h : c * (q : ℝ) ^ (-1 - η) ≤ 1 / N) : c * (N : ℝ) ^ (1 - η) ≤ q := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hqη : 0 < (q : ℝ) ^ η := Real.rpow_pos_of_pos hqR _
  have hNη : 0 < (N : ℝ) ^ η := Real.rpow_pos_of_pos hNR _
  rw [show -1 - η = -(1 + η) by ring, Real.rpow_neg hqR.le, Real.rpow_add hqR,
    Real.rpow_one, ← div_eq_mul_inv] at h
  have h' := (div_le_div_iff₀ (mul_pos hqR hqη) hNR).mp h
  have hpow := Real.rpow_le_rpow hqR.le (Nat.cast_le.mpr hqN) hη.le
  rw [sub_eq_add_neg, Real.rpow_add hNR, Real.rpow_one, Real.rpow_neg hNR.le,
    ← mul_assoc, ← div_eq_mul_inv]
  apply (div_le_iff₀ hNη).2
  exact (by simpa using h' : c * (N : ℝ) ≤ (q : ℝ) * (q : ℝ) ^ η).trans
    (mul_le_mul_of_nonneg_left hpow hqR.le)

private theorem weight_lower {s : ℝ} (hs : 0 < s) {N k : ℕ}
    (hN : 0 < N) (hk : k ≤ N) :
    (2 : ℝ) ^ (-s) * (N : ℝ) ^ (-s) ≤ ((N + k : ℕ) : ℝ) ^ (-s) := by
  rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  apply Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) _ (by linarith)
  exact_mod_cast (show N + k ≤ 2 * N by omega)

private theorem large_term_lower {α s t ε : ℝ} (hα : HasPowerLowerBound α)
    (β : ℚ) (hs : 0 < s) (ht : 0 < t) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∃ k : ℕ,
      C * (N : ℝ) ^ (t - s - ε) ≤ distanceTerm α β s t (N + k) := by
  let η := ε / t
  have hη : 0 < η := div_pos hε ht
  obtain ⟨c, hc, h⟩ := hα η hη
  refine ⟨(2 : ℝ) ^ (-s) * (2 : ℝ) ^ (-t) * c ^ t, by positivity, ?_⟩
  intro N hN
  obtain ⟨r, hqN, hr, k, hk, hd⟩ := nearby_in_block α β hN
  have hqR : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hden := denominator_lower hη r.den_pos hN hqN ((h _ r.den_pos).trans hr)
  have hpow := Real.rpow_le_rpow (by positivity) hden ht.le
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hNR.le _), ← Real.rpow_mul hNR.le] at hpow
  have hdist := Real.rpow_le_rpow_of_nonpos
    (shifted_distance_pos hα β (by omega : 0 < N + k)) hd (by linarith : -t ≤ 0)
  rw [Real.div_rpow (by norm_num) hqR.le, Real.rpow_neg hqR.le, div_inv_eq_mul] at hdist
  have hlocal := (mul_le_mul_of_nonneg_left hpow
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-t))).trans hdist
  have hweight := weight_lower hs hN (hk.le.trans hqN)
  have hterm := mul_le_mul hweight hlocal (by positivity)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨k, ?_⟩
  calc
    _ = ((2 : ℝ) ^ (-s) * (N : ℝ) ^ (-s)) *
        ((2 : ℝ) ^ (-t) * (c ^ t * (N : ℝ) ^ ((1 - η) * t))) := by
      have he : t - s - ε = -s + (1 - η) * t := by dsimp [η]; field_simp; ring
      rw [he, Real.rpow_add hNR]
      ring
    _ ≤ _ := hterm

/-- Every dyadic block contributes its length times the minimum weight. -/
private theorem block_lower {α s t : ℝ} (hα : HasPowerLowerBound α) (β : ℚ)
    (hs : 0 < s) (ht : 0 < t) {N : ℕ} (hN : 0 < N)
    (hS : Summable (fun k : ℕ => distanceTerm α β s t (N + k))) :
    (2 : ℝ) ^ (-s) * (N : ℝ) ^ (1 - s) ≤ ∑' k : ℕ, distanceTerm α β s t (N + k) := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    _ = ∑ _k ∈ Finset.range N, (2 : ℝ) ^ (-s) * (N : ℝ) ^ (-s) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [sub_eq_add_neg, Real.rpow_add hNR, Real.rpow_one]
      ring
    _ ≤ ∑ k ∈ Finset.range N, distanceTerm α β s t (N + k) := by
      apply Finset.sum_le_sum
      intro k hk
      have hw := weight_lower hs hN (Finset.mem_range.mp hk).le
      have hd := integerDistance_le_half (((N + k : ℕ) : ℝ) * α - β)
      have hdist := Real.rpow_le_rpow_of_nonpos
        (shifted_distance_pos hα β (by omega : 0 < N + k)) (hd.trans (by norm_num : (1:ℝ)/2 ≤ 1))
        (by linarith : -t ≤ 0)
      rw [Real.one_rpow] at hdist
      exact hw.trans (le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) hdist)
    _ ≤ _ := hS.sum_le_tsum _ (fun k _ => distanceTerm_nonneg α β s t (N + k))

/-- Lower power bound for the tail, with arbitrary positive loss. -/
theorem distance_tail_lower {α s t : ℝ} (hα : HasPowerLowerBound α) (β : ℚ)
    (hs : 0 < s) (ht : 0 < t) (hS : Summable (distanceTerm α β s t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      C * (N : ℝ) ^ (max 1 t - s - ε) ≤ ∑' k : ℕ, distanceTerm α β s t (N + k) := by
  have hsums (N : ℕ) : Summable (fun k : ℕ => distanceTerm α β s t (N + k)) :=
    hS.comp_injective (show Function.Injective (fun k : ℕ => N + k) from fun _ _ eq => Nat.add_left_cancel eq)
  rcases le_total t 1 with ht1 | h1t
  · refine ⟨(2 : ℝ) ^ (-s), by positivity, ?_⟩
    intro N hN
    rw [max_eq_left ht1]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1
      (by linarith : 1 - s - ε ≤ 1 - s)) (by positivity)).trans ?_
    exact block_lower hα β hs ht hN (hsums N)
  · obtain ⟨C, hC, h⟩ := large_term_lower hα β hs ht hε
    refine ⟨C, hC, ?_⟩
    intro N hN
    rw [max_eq_right h1t]
    obtain ⟨k, hk⟩ := h N hN
    exact hk.trans ((hsums N).le_tsum k (fun j _ => distanceTerm_nonneg α β s t (N + j)))

end SmallDivisors
