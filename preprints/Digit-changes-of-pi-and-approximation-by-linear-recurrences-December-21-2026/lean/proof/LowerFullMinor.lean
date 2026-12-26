import LowerTruncation
import UpperRows
import UpperTranslation

namespace PiClose

open scoped BigOperators
open OAI.PiExponent RowTranslation

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

theorem lower_det_unit_ordered (D : Matrix ι ι ℂ) (s : ι → ℕ)
    (hdiag : ∀ i, D i i = 1) (htri : ∀ i j, i ≠ j → D i j ≠ 0 → s j < s i) :
    D.det = 1 := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [hdiag]
  · intro σ _ hσ
    have hn : ∃ i, D (σ i) i = 0 := by
      by_contra! h
      have hle (i : ι) : s i ≤ s (σ i) := by
        by_cases hi : σ i = i
        · rw [hi]
        · exact (htri _ _ hi (h i)).le
      have hs : (∑ i, s i) = ∑ i, s (σ i) := (Equiv.sum_comp σ s).symm
      have hpoint (i : ι) : s i = s (σ i) :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hs i (Finset.mem_univ i)
      apply hσ
      ext i
      by_contra hi
      exact (Nat.ne_of_lt (htri _ _ hi (h i))) (hpoint i)
    obtain ⟨i, hi⟩ := hn
    have hz : (∏ h, D (σ h) h) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hz, smul_zero]
  · simp

def lowerShiftMatrix (T : Fin m → ℕ) (j s : ι → ℕ) (β : ι → Fin m →₀ ℕ) :
    Matrix ι ι ℂ :=
  fun i h => if j i = j h then lowerShiftScalar T (s i) (s h) (β i) (β h) else 0

def lowerFullMinor (r : Fin m → ℂ) (j s l : ι → ℕ) (β : ι → Fin m →₀ ℕ)
    (α : ι → Fin m → ℕ) : Matrix ι ι ℂ :=
  fun i h => fullPeriodEntry r (j i) (s i) (l h) (β i) (α h)

theorem lower_det_shiftMatrix (T : Fin m → ℕ) (hT : ∀ a, 0 < T a)
    (j s : ι → ℕ) (β : ι → Fin m →₀ ℕ)
    (hinj : Function.Injective (fun i => (j i, s i, β i))) :
    (lowerShiftMatrix T j s β).det = 1 := by
  apply lower_det_unit_ordered _ s
  · intro i
    simp [lowerShiftMatrix, lowerShiftScalar_diag]
  · intro i h hne hn
    have hj : j i = j h := by
      by_contra hh
      simp [lowerShiftMatrix, hh] at hn
    have hs : lowerShiftScalar T (s i) (s h) (β i) (β h) ≠ 0 := by
      simpa only [lowerShiftMatrix, ite_eq_left hj] using hn
    apply lowerShiftScalar_lt T hT _ _ _ _ hs
    intro he
    exact hne (hinj (Prod.ext hj he.symm))

theorem lower_coeff_shift_sum (T : Fin m → ℕ) (s : ℕ) (β : Fin m →₀ ℕ)
    (P : MvPolynomial (Fin m) (PowerSeries ℂ)) (S : Finset (Fin m →₀ ℕ))
    (hS : P.support ⊆ S) :
    PowerSeries.coeff s ((shift (lowerTail T) P).coeff β) =
      ∑ u ∈ S ×ˢ Finset.range (s + 1),
        lowerShiftScalar T s u.2 β u.1 * PowerSeries.coeff u.2 (P.coeff u.1) := by
  rw [coeff_shift_over _ _ _ _ hS, map_sum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro γ _
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- In the convolution, the coefficient of the substituting series has index s - t.
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have htt : s - (s - t) = t := Nat.sub_sub_self ht'
  simp [lowerShiftScalar, ht', htt]

omit [DecidableEq ι] in
theorem lower_minor_eq_shift_mul (p : Fin m → ℤ) (q T : Fin m → ℕ)
    (j s l : ι → ℕ) (β : ι → Fin m →₀ ℕ) (α : ι → Fin m → ℕ)
    (hinj : Function.Injective (fun i => (j i, s i, β i)))
    (hclosed : ∀ i t γ, lowerShiftScalar T (s i) t (β i) γ ≠ 0 →
      ∃ h, j h = j i ∧ s h = t ∧ β h = γ) :
    lowerMinor p q T j s l (fun i a => β i a) α =
      lowerShiftMatrix T j s β * lowerFullMinor (MatrixArithmetic.rationalCenters p q) j s l β α := by
  classical
  ext i b
  let r := MatrixArithmetic.rationalCenters p q
  let P := lowerFullImage r (j i) (l b) (α b)
  let S := P.support ∪ Finset.univ.image β
  have hS : P.support ⊆ S := Finset.subset_union_left
  have hβ : InterpolationMatrix.exponentVector (fun a => β i a) = β i := by
    ext a
    simp
  change InterpolationMatrix.entry _ _ _ _ _ _ _ = _
  rw [← MatrixTranslation.formalMonomialImage_coeff, hβ, lowerTruncatedImage_eq_shift]
  change PowerSeries.coeff (s i) ((shift (lowerTail T) P).coeff (β i)) = _
  rw [lower_coeff_shift_sum _ _ _ _ S hS, Matrix.mul_apply]
  let F (u : (Fin m →₀ ℕ) × ℕ)
      (hn : lowerShiftScalar T (s i) u.2 (β i) u.1 * PowerSeries.coeff u.2 (P.coeff u.1) ≠ 0) : ι :=
    (hclosed i u.2 u.1 (left_ne_zero_of_mul hn)).choose
  have hF (u) (hn) : j (F u hn) = j i ∧ s (F u hn) = u.2 ∧ β (F u hn) = u.1 :=
    (hclosed i u.2 u.1 (left_ne_zero_of_mul hn)).choose_spec
  refine Finset.sum_bij_ne_zero (fun u _ hn => F u hn) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro u _ hu v _ hv he
    apply Prod.ext
    · rw [← (hF u hu).2.2, ← (hF v hv).2.2, he]
    · rw [← (hF u hu).2.1, ← (hF v hv).2.1, he]
  · intro h _ hn
    have hj : j h = j i := by
      by_contra hh
      simp [lowerShiftMatrix, Ne.symm hh] at hn
    have hn' : lowerShiftScalar T (s i) (s h) (β i) (β h) *
        PowerSeries.coeff (s h) (P.coeff (β h)) ≠ 0 := by
      simpa only [lowerShiftMatrix, hj, ite_true, lowerFullMinor, fullPeriodEntry, P, r,
        lowerFullImage] using hn
    have ht := (lowerShiftScalar_nonzero _ _ _ _ _ (left_ne_zero_of_mul hn')).1
    refine ⟨(β h, s h), Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (Nat.lt_succ_of_le ht)⟩,
      hn', ?_⟩
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem β (Finset.mem_univ h))
    · apply hinj
      exact Prod.ext ((hF _ hn').1.trans hj.symm) (Prod.ext (hF _ hn').2.1 (hF _ hn').2.2)
  · intro u _ hn
    obtain ⟨hj, hs, hβ'⟩ := hF u hn
    simp only [lowerShiftMatrix, lowerFullMinor, fullPeriodEntry, hj, ite_true,
      hs, hβ', P, r, lowerFullImage]

theorem lower_det_truncation (p : Fin m → ℤ) (q T : Fin m → ℕ)
    (j s l : ι → ℕ) (β : ι → Fin m →₀ ℕ) (α : ι → Fin m → ℕ)
    (hT : ∀ a, 0 < T a)
    (hinj : Function.Injective (fun i => (j i, s i, β i)))
    (hclosed : ∀ i t γ, lowerShiftScalar T (s i) t (β i) γ ≠ 0 →
      ∃ h, j h = j i ∧ s h = t ∧ β h = γ) :
    (lowerMinor p q T j s l (fun i a => β i a) α).det =
      (lowerFullMinor (MatrixArithmetic.rationalCenters p q) j s l β α).det := by
  rw [lower_minor_eq_shift_mul p q T j s l β α hinj hclosed, Matrix.det_mul,
    lower_det_shiftMatrix T hT j s β hinj, one_mul]

end

end PiClose
