import MeanStandard

namespace PiClose

noncomputable section

open scoped BigOperators
open Set Submodule MvPolynomial

variable {n K : ℕ} {v w : Fin n → ℚ}
  {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}

/-- A full-row basis satisfying the greedy criterion against all earlier columns. -/
structure MeanCutoffBasis (J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ)
    (v w : Fin n → ℚ) (H : ℚ) where
  columns : Finset (MeanExp w)
  rowEquiv : JetRows K v H ≃ ↥columns
  indep : LinearIndepOn ℂ (meanJetColumn (v := v) (H := H) J) (columns : Set (MeanExp w))
  skip : ∀ i ∉ columns,
    meanJetColumn (v := v) (H := H) J i ∈
      columnSpan (K := ℂ) (meanJetColumn J) (columns.filter (· < i))

def MeanCutoffBasis.matrix {H : ℚ} (b : MeanCutoffBasis J v w H) :
    Matrix (JetRows K v H) (JetRows K v H) ℂ :=
  selectedMinor (meanJetColumn J) (fun r => (b.rowEquiv r).val)

theorem MeanCutoffBasis.mem_iff {H : ℚ} (b : MeanCutoffBasis J v w H) (a : MeanExp w) :
    a ∈ b.columns ↔ ¬ MeanLeadingRelation J v H a := by
  classical
  rw [meanLeadingRelation_iff_notMem_greedy b.indep b.skip, not_not]

theorem MeanCutoffBasis.columns_card {H : ℚ} (b : MeanCutoffBasis J v w H)
    [Fintype (JetRows K v H)] : b.columns.card = Fintype.card (JetRows K v H) := by
  simpa using (Fintype.card_congr b.rowEquiv).symm

theorem meanCutoffBasis_of_interpolation {B H : ℚ} (hw : ∀ i, 0 < w i)
    [Fintype (JetRows K v H)] [DecidableEq (JetRows K v H)]
    (h : ∀ q : JetRows K v H → ℂ, ∃ p,
      (∀ a ∈ p.support, jetWeight w a ≤ B) ∧ meanJetEval J p = q) :
    ∃ b : MeanCutoffBasis J v w H, b.matrix.det ≠ 0 ∧
      ∀ a ∈ b.columns, jetWeight w a.exponent ≤ B := by
  obtain ⟨b, e, hdet, hsub, hi, hs, _⟩ := exists_jetGreedyMinor hw J h
  exact ⟨⟨b, e, hi, hs⟩, hdet, fun a ha => mem_meanDegreeSet.mp (hsub ha)⟩

theorem MeanCutoffBasis.sum_le {H : ℚ} (b : MeanCutoffBasis J v w H)
    (t : Finset (MeanExp w)) (ht : t.card = b.columns.card)
    (hi : LinearIndepOn ℂ (meanJetColumn (v := v) (H := H) J) (t : Set (MeanExp w))) :
    (∑ i ∈ b.columns, jetWeight w i.exponent) ≤ ∑ i ∈ t, jetWeight w i.exponent := by
  let c := meanJetColumn (v := v) (H := H) (w := w) J
  have hg : IsGreedyBasis (K := ℂ) c (b.columns ∪ t) b.columns :=
    ⟨Finset.subset_union_left, b.indep, fun a _ => b.skip a⟩
  exact hg.sum_le Finset.subset_union_right hi ht _ (MeanExp.weight_mono w)

theorem MeanCutoffBasis.no_mem_add {H G : ℚ} (b : MeanCutoffBasis J v w H)
    {a q : MeanExp w}
    (hr : MeanLeadingRelation J v G q)
    (ha : MeanLeadingRelation J v (H - G) a) :
    a + q ∉ b.columns := by
  intro hmem
  apply (b.mem_iff (a + q)).mp hmem
  simpa only [sub_add_cancel] using ha.mul hr

theorem meanLeadingRelation_of_nonpos {H : ℚ} (hH : H ≤ 0) (hv : ∀ i, 0 ≤ v i)
    (a : MeanExp w) : MeanLeadingRelation J v H a := by
  refine ⟨monomial a.exponent 1, ?_, ?_⟩
  · simpa using (meanMonic_monomial_sub (q := 0) (a := a) (by simp))
  · intro j i hi
    have h0 : 0 ≤ jetWeight v i := Finset.sum_nonneg fun k _ =>
      mul_nonneg (hv k) (Nat.cast_nonneg _)
    exact False.elim ((not_lt_of_ge (hH.trans h0)) hi)

theorem MeanCutoffBasis.tail_count {H G : ℚ} (b : MeanCutoffBasis J v w H)
    (d : MeanCutoffBasis J v w (H - G)) (i : Fin n) (r : ℕ)
    (hr : MeanLeadingRelation J v G (MeanExp.ofExponent (Finsupp.single i r) : MeanExp w)) :
    (b.columns.filter (fun a => r ≤ a.exponent i)).card ≤ d.columns.card := by
  classical
  let shift : MeanExp w → MeanExp w := fun a =>
    MeanExp.ofExponent (a.exponent - Finsupp.single i r)
  have hsum (a : MeanExp w) (ha : a ∈ b.columns.filter (fun a => r ≤ a.exponent i)) :
      shift a + MeanExp.ofExponent (Finsupp.single i r) = a := by
    change a.exponent - Finsupp.single i r + Finsupp.single i r = a.exponent
    apply tsub_add_cancel_of_le
    intro j
    by_cases h : j = i
    · subst j
      simpa using (Finset.mem_filter.mp ha).2
    · simp [Finsupp.single_eq_of_ne h]
  apply Finset.card_le_card_of_injOn shift
  · intro a ha
    have hab := (Finset.mem_filter.mp ha).1
    apply (d.mem_iff _).mpr
    intro hrel
    apply b.no_mem_add hr hrel
    rw [hsum a ha]
    exact hab
  · intro a ha a' ha' he
    rw [← hsum a ha, ← hsum a' ha', he]

theorem MeanCutoffBasis.tail_empty {H G : ℚ} (b : MeanCutoffBasis J v w H)
    (hHG : H ≤ G) (hv : ∀ i, 0 ≤ v i)
    (i : Fin n) (r : ℕ)
    (hr : MeanLeadingRelation J v G (MeanExp.ofExponent (Finsupp.single i r) : MeanExp w)) :
    b.columns.filter (fun a => r ≤ a.exponent i) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hsum : a.exponent - Finsupp.single i r + Finsupp.single i r = a.exponent := by
    apply tsub_add_cancel_of_le
    intro j
    by_cases h : j = i
    · subst j
      simpa using (Finset.mem_filter.mp ha).2
    · simp [Finsupp.single_eq_of_ne h]
  have he : MeanExp.ofExponent (a.exponent - Finsupp.single i r) +
      (MeanExp.ofExponent (Finsupp.single i r) : MeanExp w) = a := hsum
  exact b.no_mem_add hr (meanLeadingRelation_of_nonpos (sub_nonpos.mpr hHG) hv _)
    (he ▸ (Finset.mem_filter.mp ha).1)

end

end PiClose

