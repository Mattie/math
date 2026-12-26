import MonomialBox

/-!
A slope that approaches an irrational number precludes relations between
a fixed finite collection of separated powers with rational coefficients.
-/

noncomputable section
namespace BinaryRank

open Filter Topology
open scoped Classical
variable {F : Ultrafilter ℕ} {E : ℕ}

theorem shift_limit (F : Ultrafilter ℕ) (a : Fin E → ℤ) (s : ℕ → Fin E → ℕ) :
    ∃ y : ℚ, Tendsto (correction a s) F (𝓝 (y:ℝ)) := by
  have step (i : Fin E) : ∃ y : ℚ, Tendsto (fun m => (a i:ℝ) / 2^(s m i)) F (𝓝 (y:ℝ)) := by
    rcases constant_or_unbounded (F := F) (fun m => s m i) with ⟨c,hc⟩ | ht
    · refine ⟨(a i:ℚ) / 2^c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hc] with m hm
      push_cast
      rw [hm]
    · refine ⟨0, ?_⟩
      simpa only [div_eq_mul_inv, Rat.cast_zero, mul_zero] using
        (inverse_powers _ ht).const_mul (a i:ℝ)
  choose y hy using step
  refine ⟨∑ i, y i, ?_⟩
  rw [Rat.cast_sum]
  exact tendsto_finsetSum _ fun i _ => hy i

theorem independent_pair {x : ℝ} (hx : Irrational x) {a b : ℚ}
    (hab : a ≠ 0 ∨ b ≠ 0) : (a:ℝ) + b * x ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · have ha := hab.resolve_right (not_not.mpr hb)
    simp [hb, ha] at h
  apply hx.ne_rat (-a / b)
  push_cast
  rw [eq_div_iff (by exact_mod_cast hb : (b:ℝ) ≠ 0)]
  linarith

theorem leading_scale {B : Finset (Scale F)} (w : (B → ℚ) × (B → ℚ))
    (hw : w ≠ 0) {x : ℝ} (hx : Irrational x) {y : ℕ → ℝ} (hy : Tendsto y F (𝓝 x)) :
    ¬ ∀ᶠ m in F, ∑ j : B, (2:ℝ)^(j.val.out m) *
      ((w.1 j:ℝ) + (w.2 j:ℝ) * y m) = 0 := by
  intro h
  let T := Finset.univ.filter fun j : B => w.1 j ≠ 0 ∨ w.2 j ≠ 0
  have mem (j : B) : j ∈ T ↔ w.1 j ≠ 0 ∨ w.2 j ≠ 0 := by simp [T]
  have hne : T.Nonempty := by
    by_contra hn
    have he (j : B) : w.1 j = 0 ∧ w.2 j = 0 := by
      have g : ¬ (w.1 j ≠ 0 ∨ w.2 j ≠ 0) := fun hj => hn ⟨j,(mem j).mpr hj⟩
      simpa using g
    exact hw (Prod.ext (funext fun i => (he i).1) (funext fun i => (he i).2))
  have hmax (m : ℕ) : ∃ j ∈ (T : Set B), ∀ i ∈ T, i.val.out m ≤ j.val.out m :=
    T.exists_max_image (fun i => i.val.out m) hne
  obtain ⟨j,hj,hj'⟩ := (Ultrafilter.eventually_exists_mem_iff
    (P := fun j m => ∀ i ∈ T, i.val.out m ≤ j.val.out m)
    (f := F) T.finite_toSet).mp (Eventually.of_forall hmax)
  have ht : j ∈ T := hj
  let g (i : B) (m : ℕ) :=
    ((2:ℝ)^i.val.out m / 2^j.val.out m) * ((w.1 i:ℝ) + (w.2 i:ℝ) * y m)
  let z (i : B) := if i = j then ((w.1 j:ℝ) + (w.2 j:ℝ) * x) else 0
  have htg (i : B) (hi : i ∈ T) : Tendsto (g i) F (𝓝 (z i)) := by
    have hv := (hy.const_mul (w.2 i:ℝ)).const_add (w.1 i:ℝ)
    by_cases e : i = j
    · subst i
      simpa [g,z] using hv
    have hh : i.val ≠ j.val := fun he => e (Subtype.ext he)
    have he := smaller_ratio hh (hj'.mono fun _ hh' => hh' i hi)
    simpa only [z, ite_eq_right e, zero_mul] using he.mul hv
  have heq : (fun m => ∑ i ∈ T, g i m) =ᶠ[F] fun _ => 0 := by
    filter_upwards [h] with m hm
    have eq : (∑ i ∈ T, g i m) = ∑ i : B, g i m := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hni
      rw [mem] at hni
      push Not at hni
      simp [g, hni.1, hni.2]
    rw [eq, ← zero_div ((2:ℝ)^j.val.out m), ← hm, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    ring
  have hz := tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum T htg)
    tendsto_const_nhds heq
  have h0 : (w.1 j:ℝ) + (w.2 j:ℝ) * x = 0 := by
    simpa [z, ht] using hz
  exact independent_pair hx ((mem j).mp ht) h0

end BinaryRank
