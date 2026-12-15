module

public import Padic

@[expose] public section

/-! # Residue independence and the degree of a local field

Normalize a linear dependence by its largest coefficient, then reduce
all coefficients modulo p. The resulting nonzero digit vector gives
a sum of norm at most ‖p‖. A residue-independent family together with powers
of a sufficiently large element in the open unit ball precludes this.
-/

namespace Expo.Degree

open Finset

variable (p : ℕ) [Fact p.Prime]

private theorem norm_nat_cast (n : ℕ) :
    ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
  exact PadicComplex.norm_extends' p _

private theorem norm_prime_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_nat_cast]
  exact Padic.norm_p_lt_one

/-- Independence modulo p, with error measured in the ambient field,
implies independence over the base field. -/
theorem linearIndependent_of_digits {ι : Type*} [Fintype ι] (v : ι → ℂ_[p])
    (hi : ∀ i, ‖v i‖ ≤ 1) (hfree : ∀ c : ι → ℕ, (∀ i, c i < p) →
      (∃ i, 0 < c i) → ‖(p : ℂ_[p])‖ < ‖∑ i, (c i : ℂ_[p]) * v i‖) :
    LinearIndependent ℚ_[p] v := by
  classical
  by_contra h
  obtain ⟨g, hg, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp h
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun j ↦ ‖g j‖) ⟨i, mem_univ i⟩
  have hk0 : 0 < ‖g k‖ := (norm_pos_iff.mpr hgi).trans_le (hk i (mem_univ i))
  let f := algebraMap ℚ_[p] ℂ_[p]
  let a (j : ι) := g j / g k
  have ha (j : ι) : ‖a j‖ ≤ 1 := by
    unfold a
    rw [norm_div, div_le_one hk0]
    exact hk j (mem_univ j)
  have hs (j : ι) : PadicDisk.split p (f (a j)) := ⟨⟨a j, ha j⟩, rfl⟩
  choose c hc he using fun j ↦ PadicDisk.split_residue p (f (a j)) (hs j)
  have hck : 0 < c k := by
    by_contra! hck
    have h1 := he k
    have hak : a k = 1 := div_self (norm_pos_iff.mp hk0)
    rw [hak, map_one, Nat.eq_zero_of_le_zero hck, Nat.cast_zero, sub_zero, norm_one] at h1
    exact (norm_prime_lt_one p).not_ge h1
  have hz : ∑ j, f (a j) * v j = 0 := by
    simp only [Algebra.smul_def] at hg
    simp only [a, div_eq_inv_mul, map_mul, mul_assoc, ← mul_sum]
    change f (g k)⁻¹ * (∑ j, algebraMap ℚ_[p] ℂ_[p] (g j) * v j) = 0
    rw [hg, mul_zero]
  apply (hfree c hc ⟨k, hck⟩).not_ge
  rw [← sub_zero (∑ j, (c j : ℂ_[p]) * v j), ← hz, ← sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro j _
  rw [← sub_mul, norm_mul, norm_sub_rev]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hi j)).trans (he j)

private theorem power_sum_le {e : ℕ} (y : ℂ_[p]) (hy : ‖y‖ < 1) (c : Fin e → ℕ) :
    ‖∑ i, (c i : ℂ_[p]) * y ^ (i.val + 1)‖ ≤ ‖y‖ := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro i _
  rw [norm_mul, norm_pow, pow_succ]
  exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    (IsUltrametricDist.norm_natCast_le_one ℂ_[p] (c i))).trans
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy.le))

/-- A nonzero base-p digit polynomial without constant term is at least
as large as the last power when evaluated in the open unit ball. -/
private theorem power_sum_ge {e : ℕ} (y : ℂ_[p]) (hy : ‖y‖ < 1) (c : Fin e → ℕ)
    (hc : ∀ i, c i < p) (hne : ∃ i, 0 < c i) :
    ‖y‖ ^ e ≤ ‖∑ i, (c i : ℂ_[p]) * y ^ (i.val + 1)‖ := by
  induction e with
  | zero => obtain ⟨i, _⟩ := hne; exact Fin.elim0 i
  | succ e ih =>
    let s := ∑ i : Fin e, (c i.succ : ℂ_[p]) * y ^ (i.val + 1)
    have hs : ‖s‖ < 1 := (power_sum_le p y hy (fun i : Fin e ↦ c i.succ)).trans_lt hy
    have he : ∑ i, (c i : ℂ_[p]) * y ^ (i.val + 1) = ((c 0 : ℂ_[p]) + s) * y := by
      rw [Fin.sum_univ_succ]
      simp only [s, add_mul, sum_mul, Fin.val_zero, Fin.val_succ, zero_add, pow_one]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ y (i.val + 1), mul_assoc]
    rw [he, norm_mul, pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases h0 : c 0 = 0
    · rw [h0, Nat.cast_zero, zero_add]
      apply ih (fun i ↦ c i.succ) (fun i ↦ hc i.succ)
      obtain ⟨i, hi⟩ := hne
      cases i using Fin.cases with
      | zero => exact (hi.ne' h0).elim
      | succ i => exact ⟨i, hi⟩
    · have hp : p.Prime := Fact.out
      have hu : ‖(c 0 : ℂ_[p])‖ = 1 := by
        rw [norm_nat_cast, Padic.norm_natCast_eq_one_iff, hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) (hc 0)
      have hlt : ‖s‖ < ‖(c 0 : ℂ_[p])‖ := hs.trans_eq hu.symm
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hu]
      exact pow_le_one₀ (norm_nonneg _) hy.le

/-- A residue-independent family can be extended by the first `e` positive
powers of `y` while the last power still has norm strictly above ‖p‖. -/
theorem rank_with_powers (E : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] E]
    {r : ℕ} (v : Fin r → ℂ_[p]) (hv : ∀ i, v i ∈ E) (hi : ∀ i, ‖v i‖ ≤ 1)
    (hfree : ∀ c : Fin r → ℕ, (∀ i, c i < p) → (∃ i, 0 < c i) →
      ‖∑ i, (c i : ℂ_[p]) * v i‖ = 1)
    {e : ℕ} {y : ℂ_[p]} (hy : y ∈ E) (hlt : ‖y‖ < 1) (hgt : ‖(p : ℂ_[p])‖ < ‖y‖ ^ e) :
    r + e ≤ Module.finrank ℚ_[p] E := by
  let w : Fin r ⊕ Fin e → ℂ_[p] := Sum.elim v (fun i ↦ y ^ (i.val + 1))
  have hw (i) : w i ∈ E := by
    cases i with
    | inl i => exact hv i
    | inr i => exact E.pow_mem hy (i.val + 1)
  have hint (i) : ‖w i‖ ≤ 1 := by
    cases i with
    | inl i => exact hi i
    | inr i =>
      change ‖y ^ (i.val + 1)‖ ≤ 1
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hlt.le
  have hli : LinearIndependent ℚ_[p] w := by
    apply linearIndependent_of_digits p w hint
    intro c hc hn
    rw [Fintype.sum_sum_type]
    let a (i : Fin r) := c (.inl i)
    let b (i : Fin e) := c (.inr i)
    let A := ∑ i, (a i : ℂ_[p]) * v i
    let B := ∑ i, (b i : ℂ_[p]) * y ^ (i.val + 1)
    change ‖(p : ℂ_[p])‖ < ‖A + B‖
    by_cases ha : ∃ i, 0 < a i
    · have hA : ‖A‖ = 1 := hfree a (fun i ↦ hc (.inl i)) ha
      have hB : ‖B‖ < ‖A‖ := ((power_sum_le p y hlt b).trans_lt hlt).trans_eq hA.symm
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hB.ne', max_eq_left hB.le, hA]
      exact norm_prime_lt_one p
    · have ha0 (i) : a i = 0 := Nat.eq_zero_of_not_pos fun h ↦ ha ⟨i, h⟩
      have hb : ∃ i, 0 < b i := by
        obtain ⟨i, hi⟩ := hn
        cases i with
        | inl i => exact (ha ⟨i, hi⟩).elim
        | inr i => exact ⟨i, hi⟩
      have hA : A = 0 := by simp [A, ha0]
      rw [hA, zero_add]
      exact hgt.trans_le (power_sum_ge p y hlt b (fun i ↦ hc (.inr i)) hb)
  let f : Fin r ⊕ Fin e → E := fun i ↦ ⟨w i, hw i⟩
  have hlf : LinearIndependent ℚ_[p] f := LinearIndependent.of_comp E.val.toLinearMap hli
  simpa using hlf.fintype_card_le_finrank

/-- The residue rank is bounded by the field degree. Every element in the
open unit ball satisfies a norm bound determined by the remaining degree. -/
theorem rank_gap (E : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] E]
    {r : ℕ} (v : Fin r → ℂ_[p]) (hv : ∀ i, v i ∈ E) (hi : ∀ i, ‖v i‖ ≤ 1)
    (hfree : ∀ c : Fin r → ℕ, (∀ i, c i < p) → (∃ i, 0 < c i) →
      ‖∑ i, (c i : ℂ_[p]) * v i‖ = 1) :
    r ≤ Module.finrank ℚ_[p] E ∧ ∀ e : ℕ, Module.finrank ℚ_[p] E < r + e →
      ∀ y : ℂ_[p], y ∈ E → ‖y‖ < 1 → ‖y‖ ^ e ≤ ‖(p : ℂ_[p])‖ := by
  constructor
  · exact rank_with_powers p E v hv hi hfree (e := 0) E.zero_mem (by simp)
      (by rw [pow_zero]; exact norm_prime_lt_one p)
  · intro e hdim y hy hlt
    exact le_of_not_gt fun hgt ↦ hdim.not_ge (rank_with_powers p E v hv hi hfree hy hlt hgt)

end Expo.Degree
