import LowerExpansion

namespace PiClose

open scoped BigOperators
open OAI.PiExponent
open SameBase MatrixArithmetic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

noncomputable def lowerMinor (p : Fin m → ℤ) (q T : Fin m → ℕ)
    (j s l : ι → ℕ) (β α : ι → Fin m → ℕ) : Matrix ι ι ℂ :=
  fun i h => InterpolationMatrix.entry (rationalCenters p q)
    (fun a => InterpolationMatrix.truncatedLog (T a)) (j i) (s i) (β i) (l h) (α h)

def lowerExponents (β α : ι → Fin m → ℕ) (a : Fin m) : ℕ :=
  (∑ i, α i a) - (∑ i, β i a)

def lowerWeight (x : Fin m → ℝ) (α : Fin m → ℕ) : ℝ :=
  ∑ a, x a * (α a : ℝ)

def lowerLabelWeight (w : ℝ) (x : Fin m → ℝ) (label : ℕ × ℕ × (Fin m → ℕ)) : ℝ :=
  w * (label.2.1 : ℝ) + lowerWeight x label.2.2

omit [DecidableEq ι] in
theorem lower_shift_budget (β α k : ι → Fin m → ℕ) (σ : Equiv.Perm ι)
    (hα : ∀ i a, β i a + k i a ≤ α (σ i) a) (a : Fin m) :
    (∑ i, k i a) ≤ lowerExponents β α a ∧ (∑ i, β i a) ≤ ∑ i, α i a := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hα i a)
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => α i a)] at h
  unfold lowerExponents
  omega

omit [DecidableEq ι] in
theorem lower_total_matched_cost (n q : Fin m → ℕ) (x : Fin m → ℝ)
    (g : ℕ) (hq : ∀ a, 0 < q a) (U w : ℝ) (hU0 : 0 ≤ U) (hU1 : U ≤ 1) (hw : 0 ≤ w)
    (hx : ∀ a, Real.log (q a) ≤ x a)
    (hshare : ∀ a, U * Real.log (q a) ≤ (n a : ℝ) * Real.log g)
    (β k α : ι → Fin m → ℕ) (t l : ι → ℕ) (σ : Equiv.Perm ι)
    (ht : ∀ i, t i ≤ l (σ i)) (hα : ∀ i a, β i a + k i a ≤ α (σ i) a) :
    -(∑ i, (w * l i + lowerWeight x (α i))) + (1 - U) * (∑ i, lowerWeight x (β i)) +
        U * (∑ i, (w * t i + lowerWeight x (fun a => β i a + k i a))) +
        (∑ i, Real.log (rowScale q (β i))) + (∑ i, Real.log (columnScale q (α i))) ≤
      ((∑ i, ∑ a, n a * k i a : ℕ) : ℝ) * Real.log g := by
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    lower_matched_cost n q x g U w hU0 hU1 hw hx hshare (β i) (k i) (α (σ i))
      (t i) (l (σ i)) (ht i) (hα i))
  change (∑ i, (-(w * (l (σ i) : ℝ) + lowerWeight x (α (σ i))) +
    (1-U) * lowerWeight x (β i) +
    U * (w * (t i : ℝ) + lowerWeight x (fun a => β i a + k i a)))) ≤ _ at hp
  have hc (i : ι) : (∑ a, ((α (σ i) a : ℝ) - β i a) * Real.log (q a)) =
      Real.log (columnScale q (α (σ i))) + Real.log (rowScale q (β i)) := by
    rw [log_columnScale hq, log_rowScale hq]
    rw [show (∑ a, ((α (σ i) a : ℝ) - β i a) * Real.log (q a)) =
      ∑ a, ((α (σ i) a : ℝ) * Real.log (q a) - (β i a : ℝ) * Real.log (q a)) by
        apply Finset.sum_congr rfl
        intro a _
        ring]
    rw [Finset.sum_sub_distrib]
    ring
  simp_rw [hc] at hp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hp
  rw [Equiv.sum_comp σ (fun i => (l i : ℝ)),
    Equiv.sum_comp σ (fun i => lowerWeight x (α i)),
    Equiv.sum_comp σ (fun i => Real.log (columnScale q (α i)))] at hp
  push_cast at hp ⊢
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at *
  linarith only [hp]


/-- Sharp clearing and the arithmetic inequality before dividing by the cutoff times the row count. -/
theorem lower_finite_arithmetic (p : Fin m → ℤ) (q T c n d : Fin m → ℕ)
    (g K : ℕ) (hq : ∀ a, 0 < q a) (hg : 1 ≤ g) (hqg : ∀ a, q a = c a * g ^ n a)
    (x : Fin m → ℝ) (w U τ : ℝ) (hw : 0 < w) (hx : ∀ a, 0 < x a)
    (hlog : ∀ a, Real.log (q a) ≤ x a) (hU0 : 0 ≤ U) (hU1 : U ≤ 1)
    (hshare : ∀ a, U * Real.log (q a) ≤ (n a : ℝ) * Real.log g)
    (j s l : ι → ℕ) (β α : ι → Fin m → ℕ) (hj : ∀ i, j i < K)
    (hα : ∀ i a, α i a ≤ d a) (hdet : (lowerMinor p q T j s l β α).det ≠ 0) :
    (∀ a, (∑ i, β i a) ≤ ∑ i, α i a) ∧
    -(∑ i, (w * l i + lowerWeight x (α i))) + (1-U) * (∑ i, lowerWeight x (β i)) +
        U * (τ * Fintype.card ι -
          ∑ v ∈ Finset.range K ×ˢ realWeightedSimplex (InterpolationMatrix.columnWeights w x) τ,
            max (τ - lowerLabelWeight w x (v.1, v.2 0, fun a => v.2 a.succ)) 0) -
        Real.log (lowerDenom (lowerLCM T) (lowerExponents β α)) ≤
      Real.log ‖(lowerMinor p q T j s l β α).det‖ := by
  classical
  let A := lowerMinor p q T j s l β α
  let r (i : ι) := rowScale q (β i)
  let col (i : ι) := columnScale q (α i)
  let N : Matrix ι ι ℂ := fun i h => (r i : ℂ) * ((col h : ℂ) * A i h)
  let k (i : ι) (t : LowerChoice d (s i)) (a : Fin m) : ℕ := t.2 a
  let e (i : ι) (t : LowerChoice d (s i)) := ∑ a, n a * k i t a
  let z (i : ι) (t : LowerChoice d (s i)) : GaussianInt :=
    (∏ a, (c a : GaussianInt) ^ k i t a) * lowerScalar T (s i) (β i) t.1 (k i t)
  let C (i : ι) (t : LowerChoice d (s i)) (h : ι) :=
    pureEntry p (j i) t.1 (fun a => β i a + k i t a) (l h) (α h)
  have hN (i h : ι) : N i h = ∑ t, ((g : ℂ) ^ e i t * (z i t : ℂ) /
      (lowerDenom (lowerLCM T) (k i t) : ℂ)) * (C i t h : ℂ) :=
    lower_scaled_entry_expansion T q c n d p g hq hqg (j i) (s i) (l h) (β i) (α h) (hα h)
  have hr (i : ι) : 0 < r i := rowScale_pos hq _
  have hcol (i : ι) : 0 < col i := columnScale_pos hq _
  have hd : N.det = (∏ i, (r i : ℂ)) * (∏ i, (col i : ℂ)) * A.det :=
    Arithmetic.det_row_column_scale A _ _
  have hNdet : N.det ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hr i).ne'))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (hcol i).ne'))) hdet
  have hmatch (f : ∀ i, LowerChoice d (s i))
      (hf : Matrix.det (fun i h => C i (f i) h) ≠ 0) :
      ∃ σ : Equiv.Perm ι, (∀ i, ((f i).1 : ℕ) ≤ l (σ i)) ∧
        ∀ i a, β i a + k i (f i) a ≤ α (σ i) a := by
    obtain ⟨σ, hσ⟩ := lower_exists_matching (fun i h => C i (f i) h) hf
    have hper (i : ι) := pureEntry_ne_zero_imp p _ _ _ _ _ (hσ i)
    exact ⟨σ, fun i => (hper i).1, fun i => (hper i).2⟩
  have hE (f : ∀ i, LowerChoice d (s i)) (hf : Matrix.det (fun i h => C i (f i) h) ≠ 0)
      (a : Fin m) : (∑ i, k i (f i) a) ≤ lowerExponents β α a := by
    obtain ⟨σ, _, hσα⟩ := hmatch f hf
    exact (lower_shift_budget β α (fun i => k i (f i)) σ hσα a).1
  have hnonempty : ∃ f : ∀ i, LowerChoice d (s i), Matrix.det (fun i h => C i (f i) h) ≠ 0 := by
    by_contra! hzero
    have hh := lowerClearedDetExpansion N g (lowerLCM T) (lowerExponents β α)
      (lowerLCM_pos T) k e z C hN hE
    simp only [hzero, mul_zero, map_zero, Finset.sum_const_zero] at hh
    exact mul_ne_zero (by exact_mod_cast (lowerDenom_pos _ _ (lowerLCM_pos T)).ne') hNdet hh
  have hexp (a : Fin m) : (∑ i, β i a) ≤ ∑ i, α i a := by
    obtain ⟨f, hf⟩ := hnonempty
    obtain ⟨σ, _, hσα⟩ := hmatch f hf
    exact (lower_shift_budget β α (fun i => k i (f i)) σ hσα a).2
  refine ⟨hexp, ?_⟩
  let S := Finset.range K ×ˢ realWeightedSimplex (InterpolationMatrix.columnWeights w x) τ
  let W (v : ℕ × (Fin (m + 1) → ℕ)) := lowerLabelWeight w x (v.1, v.2 0, fun a => v.2 a.succ)
  let B := -(∑ i, (w * l i + lowerWeight x (α i))) + (1-U) * (∑ i, lowerWeight x (β i)) +
    U * (τ * Fintype.card ι - ∑ v ∈ S, max (τ - W v) 0)
  have hB (f : ∀ i, LowerChoice d (s i)) (hf : Matrix.det (fun i h => C i (f i) h) ≠ 0) :
      B + (∑ i, Real.log (r i)) + (∑ i, Real.log (col i)) ≤
        ((∑ i, e i (f i) : ℕ) : ℝ) * Real.log g := by
    obtain ⟨σ, hσt, hσα⟩ := hmatch f hf
    let γ (i : ι) (a : Fin m) := β i a + k i (f i) a
    let label (i : ι) : ℕ × (Fin (m + 1) → ℕ) := (j i, Fin.cases ((f i).1 : ℕ) (γ i))
    have ht (i : ι) : (label i).2 0 = ((f i).1 : ℕ) := rfl
    have hγ (i : ι) (a : Fin m) : (label i).2 a.succ = γ i a := rfl
    have hlab : Function.Injective label := by
      intro i i' hi
      by_contra hne
      apply hf
      apply Matrix.det_zero_of_row_eq hne
      funext h
      have hj' : j i = j i' := congrArg Prod.fst hi
      have ht' := congrArg (fun v => v.2 0) hi
      have hγ' := congrArg (fun v => fun a : Fin m => v.2 a.succ) hi
      change pureEntry p (j i) (f i).1 (γ i) (l h) (α h) =
        pureEntry p (j i') (f i').1 (γ i') (l h) (α h)
      rw [hj', show ((f i).1 : ℕ) = (f i').1 from ht', show γ i = γ i' from hγ']
    have hS (i : ι) (hi : W (label i) < τ) : label i ∈ S := by
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_range.mpr (hj i), ?_⟩
      exact (InterpolationMatrix.column_mem_iff hw hx _).mpr hi.le
    have hweight := lower_sum_weight_ge label hlab W τ S hS
    have hsum := lower_total_matched_cost n q x g hq U w hU0 hU1 hw.le hlog hshare
      β (fun i => k i (f i)) α (fun i => (f i).1) l σ hσt hσα
    have hweighted := mul_le_mul_of_nonneg_left hweight hU0
    change U * (τ * Fintype.card ι - ∑ v ∈ S, max (τ - W v) 0) ≤
      U * (∑ i, (w * ((f i).1 : ℕ) + lowerWeight x (γ i))) at hweighted
    dsimp only [B, r, col, e]
    linarith only [hweighted, hsum]
  have h := lowerClearedLogBound N g hg (lowerLCM T) (lowerExponents β α)
    (lowerLCM_pos T) k e z C hN hE _ hB hNdet
  rw [hd, norm_mul, norm_mul, norm_prod, norm_prod] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr _), abs_of_pos (hcol _)] at h
  have hrp : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  have hcp : 0 < ∏ i, col i := Finset.prod_pos (fun i _ => hcol i)
  rw [Real.log_mul (mul_pos hrp hcp).ne' (norm_ne_zero_iff.mpr hdet),
    Real.log_mul hrp.ne' hcp.ne', Real.log_prod (fun i _ => (hr i).ne'),
    Real.log_prod (fun i _ => (hcol i).ne')] at h
  change B - _ ≤ _
  linarith only [h]

end PiClose
