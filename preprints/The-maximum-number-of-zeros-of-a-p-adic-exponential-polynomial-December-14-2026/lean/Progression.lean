module

public import Padic
public import Recurrence
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section

/-!
# Large coefficients in an arithmetic progression

Suppose that a monic polynomial supported on multiples of `M` annihilates
a recurrence up to an error strictly below a given threshold. In each
congruence class modulo `M` that reaches this threshold, the first such
index is below the degree of the polynomial. A compactness argument
supplies the finite residue cover used to construct the approximate
annihilator over a fixed local field.
-/

noncomputable section

namespace Expo.Third

open Polynomial Ball

private theorem shift_sum {R K : Type*} [CommRing R] [CommRing K]
    (ι : R →+* K) (a : ℕ → K) (P : R[X]) (t : ℕ) :
    Recurrence.functional a (P.map ι * X ^ t) =
      ∑ i ∈ Finset.range (P.natDegree + 1), ι (P.coeff i) * a (i + t) := by
  conv => lhs; rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, mul_assoc, ← pow_add,
    ← smul_eq_C_mul, map_smul, smul_eq_mul, Recurrence.functional_pow]

private theorem sum_small {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {s : Finset ℕ} {g : ℕ → K} {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, ‖g i‖ < r) :
    ‖∑ i ∈ s, g i‖ < r := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simpa only [hs, Finset.sum_empty, norm_zero] using hr
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs g
  exact hle.trans_lt (h i hi)

/-- If the recurrence error is smaller than `‖a d‖`, a term at least as
large occurs in the same progression below the degree of the approximate
annihilator. -/
theorem progression {R K : Type*} [CommRing R] [IsDomain R]
    [NontriviallyNormedField K] [IsUltrametricDist K]
    (ι : R →+* K) (hint : ∀ a : R, ‖ι a‖ ≤ 1) (l : List R) (a : ℕ → K)
    (hr : Endpoint.Recurs (Recurrence.functional a) ((l.map (fun x => X - C x)).prod.map ι))
    (d : ℕ) {u : R} {w M : ℕ} (hs : ∀ j : ℕ, ‖ι u‖ ^ w * ‖a j‖ < ‖a d‖)
    (P A B : R[X]) (hm : P.Monic) (hc : ∀ j, P.coeff j ≠ 0 → M ∣ j)
    (heq : P = (l.map (fun x => X - C x)).prod * A + C (u ^ w) * B) :
    ∃ j < P.natDegree, j ≤ d ∧ M ∣ d - j ∧ ‖a d‖ ≤ ‖a j‖ := by
  classical
  have hd : 0 < ‖a d‖ :=
    (mul_nonneg (pow_nonneg (norm_nonneg _) w) (norm_nonneg _)).trans_lt (hs d)
  -- The recurrence kills every shift of the exact multiple, leaving only the error.
  have hsmall (t : ℕ) : ‖Recurrence.functional a (P.map ι * X ^ t)‖ < ‖a d‖ := by
    rw [heq, Polynomial.map_add, Polynomial.map_mul, add_mul, map_add,
      hr _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _), zero_add, shift_sum]
    apply sum_small hd
    intro i _
    rw [coeff_C_mul, map_mul, map_pow, norm_mul, norm_mul, norm_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (hint _)) (pow_nonneg (norm_nonneg _) _)).trans_lt
        (hs _)
  have hex : ∃ j, j ≤ d ∧ M ∣ d - j ∧ ‖a d‖ ≤ ‖a j‖ :=
    ⟨d, le_rfl, by rw [Nat.sub_self]; exact dvd_zero _, le_rfl⟩
  let j := Nat.find hex
  obtain ⟨hj, hM, hlarge⟩ := Nat.find_spec hex
  refine ⟨j, ?_, hj, hM, hlarge⟩
  by_contra! hj'
  -- Align the leading term with the least eligible index j. Every other
  -- nonzero term then lies strictly earlier in the same progression.
  let t := j - P.natDegree
  have ht : P.natDegree + t = j := Nat.add_sub_of_le hj'
  have hdeg : M ∣ P.natDegree := hc _ (by rw [hm.coeff_natDegree]; exact one_ne_zero)
  have hlow : ‖∑ i ∈ Finset.range P.natDegree, ι (P.coeff i) * a (i + t)‖ < ‖a d‖ := by
    apply sum_small hd
    intro i hi
    by_cases hzero : P.coeff i = 0
    · simpa only [hzero, map_zero, zero_mul, norm_zero] using hd
    have hi' := Finset.mem_range.mp hi
    have hlt : i + t < j := (Nat.add_lt_add_right hi' t).trans_eq ht
    have hdiv : M ∣ d - (i + t) := by
      rw [show d - (i + t) = d - j + (P.natDegree - i) by omega]
      exact dvd_add hM (Nat.dvd_sub hdeg (hc i hzero))
    have hprev : ‖a (i + t)‖ < ‖a d‖ :=
      lt_of_not_ge fun h => Nat.find_min hex hlt ⟨hlt.le.trans hj, hdiv, h⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hint _)).trans_lt hprev
  have h := hsmall t
  rw [shift_sum, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul, ht,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hlow.trans_le hlarge).ne,
    max_eq_right (hlow.le.trans hlarge)] at h
  exact h.not_ge hlarge

/-- Representatives of radius-one open balls in the integer ring of `E`
cover all its integral elements modulo an element of maximal small norm. -/
theorem cover (p : ℕ) [Fact p.Prime] (E : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] E] (u : integers ℂ_[p]) (hu : (u : ℂ_[p]) ≠ 0)
    (hmax : ∀ y : ℂ_[p], y ∈ E → ‖y‖ < 1 → ‖y‖ ≤ ‖(u : ℂ_[p])‖) :
    ∃ S : List (integers ℂ_[p]), ∀ x : integers ℂ_[p], (x : ℂ_[p]) ∈ E →
      ∃ a ∈ S, u ∣ x - a := by
  have : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
  obtain ⟨t, ht, hfin, hcov⟩ :=
    (isCompact_closedBall (0 : E) 1).finite_cover_balls (e := 1) zero_lt_one
  let : Fintype t := hfin.fintype
  let lift : t → integers ℂ_[p] := fun y => ⟨((y : E) : ℂ_[p]), by
    change ‖(y : E)‖ ≤ 1
    simpa only [Metric.mem_closedBall, dist_zero_right] using ht y.property⟩
  refine ⟨(Finset.univ : Finset t).toList.map lift, ?_⟩
  intro x hx
  let z : E := ⟨x, hx⟩
  have hz : z ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Ball.le_one x
  obtain ⟨y, hy, hzy⟩ : ∃ y ∈ t, ‖z - y‖ < 1 := by
    simpa only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, exists_prop] using hcov hz
  refine ⟨lift ⟨y, hy⟩, List.mem_map.mpr ⟨⟨y, hy⟩, by simp, rfl⟩, ?_⟩
  exact (Ball.dvd_iff hu).mpr (hmax _ (E.sub_mem hx y.property) hzy)

end Expo.Third

end
