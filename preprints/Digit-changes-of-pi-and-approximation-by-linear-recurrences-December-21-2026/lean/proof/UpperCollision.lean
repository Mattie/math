import OAI.NumberTheory.PiExponent.Analysis.AnalyticDeterminantCollision

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.Collision

namespace PiClose

theorem split_collision_geometric_sum_le
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (group : ι → κ) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (N : ℕ) :
    (∑ f ∈ (Finset.univ : Finset (ι → Fin N)).filter
        (fun f => Function.Injective (fun i => (group i, (f i : ℕ)))),
      (v * u) ^ (∑ i, (f i : ℕ))) ≤
      v ^ (∑ a, (multiplicity Finset.univ group a).choose 2) *
        ((1 - u)⁻¹) ^ Fintype.card ι := by
  classical
  let good := (Finset.univ : Finset (ι → Fin N)).filter
    (fun f => Function.Injective (fun i => (group i, (f i : ℕ))))
  let C := ∑ a, (multiplicity Finset.univ group a).choose 2
  have hpoint : ∀ f ∈ good,
      (v * u) ^ (∑ i, (f i : ℕ)) ≤ v ^ C * u ^ (∑ i, (f i : ℕ)) := by
    intro f hf
    have hinj := (Finset.mem_filter.mp hf).2
    have hdeg : C ≤ ∑ i, (f i : ℕ) :=
      sum_choose_multiplicity_le_sum_degree_univ group (fun i => (f i : ℕ)) hinj
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hv0 hv1 hdeg)
      (pow_nonneg hu0 _)
  calc
    _ ≤ ∑ f ∈ good, v ^ C * u ^ (∑ i, (f i : ℕ)) :=
      Finset.sum_le_sum hpoint
    _ = v ^ C * ∑ f ∈ good, u ^ (∑ i, (f i : ℕ)) := by rw [Finset.mul_sum]
    _ ≤ v ^ C * ∑ f : ι → Fin N, u ^ (∑ i, (f i : ℕ)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hv0 C)
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro f _ _
      exact pow_nonneg hu0 _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_pow_degree_assignments_le hu0 hu1 N)
      (pow_nonneg hv0 C)

theorem norm_det_le_factorial_mul_column_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (D : ι → ℝ) (_hD : ∀ j, 0 ≤ D j) (hA : ∀ i j, ‖A i j‖ ≤ D j) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * (∏ j, D j) := by
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, ‖σ.sign • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i, ‖A (σ i) i‖ := by
      apply Finset.sum_congr rfl
      intro σ _
      rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs, norm_prod]
    _ ≤ ∑ _σ : Equiv.Perm ι, (∏ j, D j) := by
      apply Finset.sum_le_sum
      intro σ _
      calc
        _ ≤ ∏ index : ι, D index := Finset.prod_le_prod₀
          (fun index _ => norm_nonneg _)
          (fun index _ => hA (σ index) index)
        _ = (∏ j, D j) := rfl
    _ = _ := by simp [Fintype.card_perm]

theorem finite_collision_bound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (group : ι → κ) (B : ι → ℕ → ℂ) (C : κ → ℕ → ι → ℂ)
    (D L : ι → ℝ) (u v : ℝ) (hD : ∀ j, 0 ≤ D j) (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hL : ∀ i, 0 ≤ L i)
    (hC : ∀ a d j, ‖C a d j‖ ≤ D j)
    (hB : ∀ i d, ‖B i d‖ ≤ L i * (v * u) ^ d) (N : ℕ) :
    ‖Matrix.det (fun i j => ∑ d : Fin N, B i d * C (group i) d j)‖ ≤
      ((Fintype.card ι).factorial * (∏ j, D j) * (∏ i, L i)) *
        v ^ (∑ a, (Collision.multiplicity Finset.univ group a).choose 2) *
          ((1 - u)⁻¹) ^ Fintype.card ι := by
  classical
  let good := (Finset.univ : Finset (ι → Fin N)).filter
    (fun f => Function.Injective (fun i => (group i, (f i : ℕ))))
  let Q := (Fintype.card ι).factorial * (∏ j, D j) * (∏ i, L i)
  have hQ : 0 ≤ Q :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ => hD j))
      (Finset.prod_nonneg fun i _ => hL i)
  have hexpand : Matrix.det (fun i j => ∑ d : Fin N, B i d * C (group i) d j) =
      ∑ f ∈ good, (∏ i, B i (f i)) * Matrix.det (fun i j => C (group i) (f i) j) := by
    rw [FiniteDeterminantCollision.det_finite_row_sum group (fun i (d : Fin N) => B i d)
      (fun a (d : Fin N) j => C a d j)]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f _ hf
    have hn : ¬ Function.Injective (fun i => (group i, (f i : ℕ))) := by
      simpa [good] using hf
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hn
    have hg : group i = group j := congrArg Prod.fst hij
    have hd : (f i : ℕ) = (f j : ℕ) := congrArg Prod.snd hij
    have hz : Matrix.det (fun r c => C (group r) (f r) c) = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      funext c
      simp only [hg, hd]
    simp [hz]
  have hterm (f : ι → Fin N) :
      ‖(∏ i, B i (f i)) * Matrix.det (fun i j => C (group i) (f i) j)‖ ≤
        Q * (v * u) ^ (∑ i, (f i : ℕ)) := by
    have hbp : (∏ i, ‖B i (f i)‖) ≤ ∏ i, L i * (v * u) ^ (f i : ℕ) :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hB i (f i))
    have hcp := norm_det_le_factorial_mul_column_bounds
      (fun i j => C (group i) (f i) j) D hD (fun i j => hC _ _ _)
    rw [norm_mul, norm_prod]
    calc
      _ ≤ (∏ i, L i * (v * u) ^ (f i : ℕ)) *
          ((Fintype.card ι).factorial * (∏ j, D j)) :=
        mul_le_mul hbp hcp (norm_nonneg _) (Finset.prod_nonneg fun i _ =>
          mul_nonneg (hL i) (pow_nonneg (mul_nonneg hv0 hu0) _))
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        dsimp [Q]
        ring
  rw [hexpand]
  calc
    _ ≤ ∑ f ∈ good,
        ‖(∏ i, B i (f i)) * Matrix.det (fun i j => C (group i) (f i) j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ f ∈ good, Q * (v * u) ^ (∑ i, (f i : ℕ)) :=
      Finset.sum_le_sum (fun f _ => hterm f)
    _ = Q * ∑ f ∈ good, (v * u) ^ (∑ i, (f i : ℕ)) := by rw [Finset.mul_sum]
    _ ≤ Q * (v ^ (∑ a, (Collision.multiplicity Finset.univ group a).choose 2) *
        ((1 - u)⁻¹) ^ Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (split_collision_geometric_sum_le group hu0 hu1 hv0 hv1 N) hQ
    _ = _ := by dsimp [Q]; ring

theorem infinite_split_collision_bound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (group : ι → κ) (B : ι → ℕ → ℂ) (C : κ → ℕ → ι → ℂ)
    (D L : ι → ℝ) (u v : ℝ) (hD : ∀ j, 0 ≤ D j) (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hL : ∀ i, 0 ≤ L i)
    (hC : ∀ a d j, ‖C a d j‖ ≤ D j)
    (hB : ∀ i d, ‖B i d‖ ≤ L i * (v * u) ^ d)
    (T : Matrix ι ι ℂ)
    (hsum : ∀ i j, HasSum (fun d => B i d * C (group i) d j) (T i j)) :
    ‖T.det‖ ≤
      ((Fintype.card ι).factorial * (∏ j, D j) * (∏ i, L i)) *
        v ^ (∑ a, (multiplicity Finset.univ group a).choose 2) *
          ((1 - u)⁻¹) ^ Fintype.card ι := by
  apply norm_det_le_of_tested_series_hasSum group C B T hsum
  intro N
  have hmatrix : (fun i j => ∑ d ∈ Finset.range N, B i d * C (group i) d j) =
      (fun i j => ∑ d : Fin N, B i d * C (group i) d j) := by
    funext i j
    exact (Fin.sum_univ_eq_sum_range (fun d : ℕ => B i d * C (group i) d j) N).symm
  rw [hmatrix]
  exact finite_collision_bound group B C D L u v hD hu0 hu1 hv0 hv1
    hL hC hB N

end PiClose
