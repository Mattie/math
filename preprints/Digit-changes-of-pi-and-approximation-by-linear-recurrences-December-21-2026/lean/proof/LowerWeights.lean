import OAI.NumberTheory.PiExponent.SameBase.PartlySmoothArithmetic

namespace PiClose

open scoped BigOperators
open OAI.PiExponent

theorem lower_exists_matching {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι GaussianInt) (hA : A.det ≠ 0) :
    ∃ σ : Equiv.Perm ι, ∀ i, A i (σ i) ≠ 0 := by
  classical
  rw [Matrix.det_apply] at hA
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  refine ⟨σ.symm, fun i hi => hσ ?_⟩
  have hz : A (σ (σ.symm i)) (σ.symm i) = 0 := by simpa using hi
  have hp : (∏ j, A (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) hz
  rw [hp, smul_zero]

theorem lower_sum_weight_ge {ι Λ : Type*} [Fintype ι]
    (label : ι → Λ) (hinj : Function.Injective label) (W : Λ → ℝ)
    (τ : ℝ) (S : Finset Λ) (hS : ∀ i, W (label i) < τ → label i ∈ S) :
    τ * Fintype.card ι - (∑ a ∈ S, max (τ - W a) 0) ≤ ∑ i, W (label i) := by
  classical
  let low : Finset ι := Finset.univ.filter fun i => W (label i) < τ
  have hs : low.image label ⊆ S := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact hS i (Finset.mem_filter.mp hi).2
  have hpartial : (∑ i ∈ low, max (τ - W (label i)) 0) ≤ ∑ a ∈ S, max (τ - W a) 0 := by
    rw [← Finset.sum_image (f := fun a => max (τ - W a) 0) hinj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_right ..)
  have hsum : (∑ i, max (τ - W (label i)) 0) = ∑ i ∈ low, max (τ - W (label i)) 0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hw : ¬ W (label i) < τ := by simpa [low] using hi
    exact max_eq_right (sub_nonpos.mpr (not_lt.mp hw))
  have hweight : (∑ i, (τ - W (label i))) ≤ ∑ i, max (τ - W (label i)) 0 :=
    Finset.sum_le_sum (fun _ _ => le_max_left ..)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum] at hweight
  linarith

theorem lower_matched_cost {m : ℕ} (n q : Fin m → ℕ) (x : Fin m → ℝ)
    (g : ℕ) (U w : ℝ) (_hU0 : 0 ≤ U) (hU1 : U ≤ 1) (hw : 0 ≤ w)
    (hx : ∀ i, Real.log (q i) ≤ x i)
    (hshare : ∀ i, U * Real.log (q i) ≤ (n i : ℝ) * Real.log g)
    (β k α : Fin m → ℕ) (t l : ℕ) (ht : t ≤ l) (hα : ∀ i, β i + k i ≤ α i) :
    -(w * l + ∑ i, x i * α i) + (1-U) * (∑ i, x i * β i) +
        U * (w * t + ∑ i, x i * (β i + k i : ℕ)) ≤
      (∑ i, (n i * k i : ℕ) : ℝ) * Real.log g -
        (∑ i, ((α i : ℝ) - β i) * Real.log (q i)) := by
  have hc (i : Fin m) : (β i : ℝ) + k i ≤ α i := by exact_mod_cast hα i
  have hsign (i : Fin m) : (β i : ℝ) + U * k i - α i ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hU1) (Nat.cast_nonneg (α := ℝ) (k i)), hc i]
  have hper (i : Fin m) :
      x i * ((β i : ℝ) + U * k i - α i) ≤
        (n i : ℝ) * k i * Real.log g - ((α i : ℝ) - β i) * Real.log (q i) := by
    calc
      _ ≤ Real.log (q i) * ((β i : ℝ) + U * k i - α i) :=
        mul_le_mul_of_nonpos_right (hx i) (hsign i)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (hshare i) (Nat.cast_nonneg (α := ℝ) (k i))
        convert add_le_add_right hh (((β i : ℝ) - α i) * Real.log (q i)) using 1 <;> ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hper i)
  have hs' : (∑ i, x i * (β i : ℝ)) + U * (∑ i, x i * (k i : ℝ)) -
      (∑ i, x i * (α i : ℝ)) ≤
      (∑ i, (n i * k i : ℕ) : ℝ) * Real.log g -
        (∑ i, ((α i : ℝ) - β i) * Real.log (q i)) := by
    convert hs using 1
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Finset.sum_sub_distrib, Finset.sum_mul]
      simp only [Nat.cast_mul]
  have htw : w * (t : ℝ) ≤ w * l := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hw
  have hut : U * (w * (t : ℝ)) ≤ w * t :=
    mul_le_of_le_one_left (by positivity) hU1
  simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib]
  nlinarith only [hs', htw, hut]

end PiClose
