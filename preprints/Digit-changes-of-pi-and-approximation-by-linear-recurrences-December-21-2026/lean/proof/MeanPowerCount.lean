import MeanTail

namespace PiClose

noncomputable section

open scoped BigOperators
open Set Submodule MvPolynomial

variable {n K : ℕ} {v w : Fin n → ℚ}
  {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}

@[simp] theorem jetWeight_single (w : Fin n → ℚ) (i : Fin n) (r : ℕ) :
    jetWeight w (Finsupp.single i r) = w i * r := by
  rw [jetWeight_eq_weight, Finsupp.weight_single, nsmul_eq_mul, mul_comm]

/-- Append an extra coordinate for the tail summation index. -/
def meanLiftExponent (r : ℕ) (a : Fin n →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons r (fun i => a i))

@[simp] theorem meanLiftExponent_zero (r : ℕ) (a : Fin n →₀ ℕ) :
    meanLiftExponent r a 0 = r := by simp [meanLiftExponent]

@[simp] theorem meanLiftExponent_succ (r : ℕ) (a : Fin n →₀ ℕ) (i : Fin n) :
    meanLiftExponent r a i.succ = a i := by simp [meanLiftExponent]

theorem jetWeight_lift (d : ℚ) (v : Fin n → ℚ) (r : ℕ) (a : Fin n →₀ ℕ) :
    jetWeight (Fin.cases d v) (meanLiftExponent r a) = d * r + jetWeight v a := by
  simp [jetWeight, Fin.sum_univ_succ]

def MeanTailIndex {H : ℚ} (b : MeanCutoffBasis J v w H) (i : Fin n) :=
  {q : ℕ × ↥b.columns // q.1 < q.2.val.exponent i}

private def meanTailIndexEquiv {H : ℚ} (b : MeanCutoffBasis J v w H) (i : Fin n) :
    (Σ a : ↥b.columns, Fin (a.val.exponent i)) ≃ MeanTailIndex b i where
  toFun a := ⟨(a.2.val, a.1), a.2.isLt⟩
  invFun q := ⟨q.val.2, ⟨q.val.1, q.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {H : ℚ} (b : MeanCutoffBasis J v w H) (i : Fin n) :
    Fintype (MeanTailIndex b i) :=
  Fintype.ofEquiv _ (meanTailIndexEquiv b i)

theorem meanTailIndex_card {H : ℚ} (b : MeanCutoffBasis J v w H) (i : Fin n) :
    Fintype.card (MeanTailIndex b i) = ∑ a ∈ b.columns, a.exponent i := by
  rw [← Fintype.card_congr (meanTailIndexEquiv b i), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype b.columns (fun _ => Iff.rfl) (fun a => a.exponent i)).symm

/-- Summing the finite tail counts is bounded by one enlarged jet simplex. -/
theorem meanPowerSum_le_augmentedRows {H B c : ℚ} (b : ∀ T : ℚ, MeanCutoffBasis J v w T)
    (hw : ∀ j, 0 < w j) (hv : ∀ j, 0 < v j) (hc : 0 < c)
    (i : Fin n) (h : ∀ T : ℚ, 0 ≤ T → ∀ q : JetRows K v T → ℂ, ∃ p,
      (∀ a ∈ p.support, jetWeight w a ≤ c * T + B) ∧ meanJetEval J p = q) :
    let :=  meanJetRowsFintype (K := K) (Fin.cases (w i / c) v)
      (Fin.cases (div_pos (hw i) hc) hv) (H + (B + 1) / c)
    (∑ a ∈ (b H).columns, a.exponent i) ≤
      Fintype.card (JetRows K (Fin.cases (w i / c) v) (H + (B + 1) / c)) := by
  classical
  let D (r : ℕ) : ℚ := (w i * (r + 1 : ℕ) - (B + 1)) / c
  let sh (r : ℕ) (a : MeanExp w) : MeanExp w :=
    MeanExp.ofExponent (a.exponent - Finsupp.single i (r + 1))
  have hrel (r : ℕ) :
      MeanLeadingRelation J v (D r) (MeanExp.ofExponent (Finsupp.single i (r + 1)) : MeanExp w) := by
    by_cases hD : 0 ≤ D r
    · apply meanLeadingRelation_of_interp (B := c * D r + B) _ (h _ hD)
      change c * D r + B < jetWeight w (Finsupp.single i (r + 1))
      rw [jetWeight_single]
      have he : c * D r = w i * (r + 1 : ℕ) - (B + 1) := by
        dsimp [D]
        field_simp
      rw [he]
      linarith
    · exact meanLeadingRelation_of_nonpos (le_of_not_ge hD) (fun j => (hv j).le) _
  have hsum (a : MeanExp w) (r : ℕ) (ha : r < a.exponent i) :
      sh r a + MeanExp.ofExponent (Finsupp.single i (r + 1)) = a := by
    change a.exponent - Finsupp.single i (r + 1) + Finsupp.single i (r + 1) = a.exponent
    apply tsub_add_cancel_of_le
    intro j
    by_cases h : j = i
    · subst j
      simpa using ha
    · simp [Finsupp.single_eq_of_ne h]
  have hshift (q : MeanTailIndex (b H) i) :
      sh q.val.1 q.val.2.val ∈ (b (H - D q.val.1)).columns := by
    apply ((b (H - D q.val.1)).mem_iff _).mpr
    intro hh
    apply (b H).no_mem_add (hrel q.val.1) hh
    rw [hsum _ _ q.property]
    exact q.val.2.property
  let row (q : MeanTailIndex (b H) i) : JetRows K v (H - D q.val.1) :=
    (b (H - D q.val.1)).rowEquiv.symm ⟨_, hshift q⟩
  let inj (q : MeanTailIndex (b H) i) :
      JetRows K (Fin.cases (w i / c) v) (H + (B + 1) / c) :=
    ⟨(row q).1, ⟨meanLiftExponent q.val.1 (row q).2.val, by
      rw [jetWeight_lift]
      have hq := (row q).2.property
      have hD : D q.val.1 = w i / c * q.val.1 + w i / c - (B + 1) / c := by
        dsimp [D]
        push_cast
        ring

      linarith [div_pos (hw i) hc, hD]⟩⟩
  let :=  meanJetRowsFintype (K := K) (Fin.cases (w i / c) v)
    (Fin.cases (div_pos (hw i) hc) hv) (H + (B + 1) / c)
  rw [← meanTailIndex_card]
  apply Fintype.card_le_of_injective inj
  rintro ⟨⟨r, a⟩, ha⟩ ⟨⟨s, a'⟩, ha'⟩ he
  have hr := congrArg (fun z : JetRows K (Fin.cases (w i / c) v) (H + (B + 1) / c) =>
    z.2.val 0) he
  change meanLiftExponent r _ 0 = meanLiftExponent s _ 0 at hr
  simp only [meanLiftExponent_zero] at hr
  subst s
  let q₁ : MeanTailIndex (b H) i := ⟨(r, a), ha⟩
  let q₂ : MeanTailIndex (b H) i := ⟨(r, a'), ha'⟩
  have hrow : row q₁ = row q₂ := by
    apply Prod.ext
    · exact congrArg (fun z : JetRows K (Fin.cases (w i / c) v) (H + (B + 1) / c) => z.1) he
    · apply Subtype.ext
      ext j
      have hh := congrArg (fun z : JetRows K (Fin.cases (w i / c) v) (H + (B + 1) / c) =>
        z.2.val j.succ) he
      simpa only [inj, meanLiftExponent_succ] using hh
  have hsh : sh r a.val = sh r a'.val :=
    congrArg Subtype.val ((b (H - D r)).rowEquiv.symm.injective hrow)
  have hcol : a.val = a'.val := by
    rw [← hsum _ _ ha, ← hsum _ _ ha', hsh]
  exact Subtype.ext (Prod.ext rfl (Subtype.ext hcol))

end

end PiClose




