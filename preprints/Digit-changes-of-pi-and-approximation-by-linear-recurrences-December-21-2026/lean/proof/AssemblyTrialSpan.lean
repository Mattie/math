import AssemblyLayers

set_option maxHeartbeats 900000


namespace PiClose

noncomputable section

open scoped BigOperators
open Set Submodule MvPolynomial

variable {m K : ℕ} {a : Fin m → ℂ} {v x : Fin m → ℚ}

theorem MeanCutoffBasis.columns_mono {n K : ℕ} {v w : Fin n → ℚ}
    {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    {H T : ℚ} (bH : MeanCutoffBasis J v w H) (bT : MeanCutoffBasis J v w T)
    (hHT : H ≤ T) : bH.columns ⊆ bT.columns := by
  intro d hd
  rw [bT.mem_iff]
  exact fun hr => (bH.mem_iff d).mp hd (hr.mono hHT)

theorem meanTrial_rename_monomial (β : Fin m →₀ ℕ) :
    MvPolynomial.rename Fin.succ (monomial β (1 : ℂ)) = monomial (Finsupp.cons 0 β) 1 := by
  rw [MvPolynomial.rename_monomial, ← meanEmbDomain_eq_cons_zero]
  rw [Finsupp.embDomain_eq_mapDomain]
  rfl

theorem meanTrial_poly_expand (s : ℕ) (β : Fin m →₀ ℕ) :
    meanTrialPoly s (monomial β (1 : ℂ)) =
      ∑ j ∈ Finset.range (s + 1),
        ((-1 : ℂ) ^ (j + s) * (s.choose j : ℂ)) • monomial (Finsupp.cons j β) 1 := by
  rw [meanTrialPoly, sub_pow, Finset.sum_mul, meanTrial_rename_monomial]
  apply Finset.sum_congr rfl
  intro j _
  rw [one_pow, mul_one, MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial,
    smul_eq_mul, mul_one,
    ← MvPolynomial.C_mul_monomial]
  change (-1 : MvPolynomial (Fin (m + 1)) ℂ) ^ (j + s) *
      monomial (Finsupp.single 0 j) 1 * C (s.choose j : ℂ) * monomial (Finsupp.cons 0 β) 1 = _
  rw [show (-1 : MvPolynomial (Fin (m + 1)) ℂ) ^ (j + s) = C ((-1 : ℂ) ^ (j + s)) by simp]
  rw [mul_right_comm _ _ (C (s.choose j : ℂ)), ← map_mul, mul_assoc,
    MvPolynomial.monomial_mul_monomial, one_mul, meanCons_eq_single_add j β]
  rw [MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one]

theorem meanTrial_eval_mem_span
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    {κ H : ℚ} (hκ : 0 ≤ κ) [Fintype (JetRows K (Fin.cases κ v) H)]
    (q : meanTrialIndex (K := K) (a := a) (v := v) (x := x) b κ H) :
    meanJetEval (v := Fin.cases κ v) (H := H) (meanFullJet (K := K) a)
      (meanTrialPoly q.1 (monomial q.2.val.exponent 1)) ∈
      columnSpan (K := ℂ) (meanJetColumn (v := Fin.cases κ v) (w := Fin.cases κ x) (H := H) (meanFullJet (K := K) a))
        (meanTrialFinset (K := K) (a := a) (v := v) (x := x) b κ H) := by
  classical
  rw [meanTrial_poly_expand, map_sum]
  apply Submodule.sum_mem
  intro r hr
  have hrs : r ≤ q.1 := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have h₁ : H - κ * (q.1 : ℚ) ≤ H - κ * r := by
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hrs) hκ) _
  have hmem := (b (H - κ * (q.1 : ℚ))).columns_mono (b (H - κ * r)) h₁ q.2.property
  let q' : meanTrialIndex (K := K) (a := a) (v := v) (x := x) b κ H := ⟨r, ⟨q.2.val, hmem⟩⟩
  rw [map_smul]
  exact Submodule.smul_mem _ _ (column_mem_columnSpan _ (meanTrialExp_mem (K := K) (a := a) (v := v) (x := x) b q'))

theorem meanTrial_span_top
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    (hv : ∀ i, 0 < v i) {κ H : ℚ} (hκ : 0 < κ)
    [Fintype (JetRows K (Fin.cases κ v) H)] :
    columnSpan (K := ℂ) (meanJetColumn (v := Fin.cases κ v) (w := Fin.cases κ x) (H := H) (meanFullJet (K := K) a))
        (meanTrialFinset (K := K) (a := a) (v := v) (x := x) b κ H) = ⊤ := by
  classical
  let D (s : ℕ) := JetRows K v (H - κ * s)
  let row (s : ℕ) (r : D s) : JetRows K (Fin.cases κ v) H :=
    ⟨r.1, ⟨Finsupp.cons s r.2.val, by rw [meanWeight_cons]; linarith [r.2.property]⟩⟩
  let trials (s : ℕ) (e : MeanExp x) :=
    meanJetEval (v := Fin.cases κ v) (H := H) (meanFullJet (K := K) a)
      (meanTrialPoly s (monomial e.exponent 1))
  refine span_top_of_layer_projections _ (fun r => r.2.val 0) D row ?_
    (fun s => (b (H - κ * s)).columns) trials ?_ ?_ ?_
  · intro r
    let r' : D (r.2.val 0) := ⟨r.1, ⟨r.2.val.tail, by
        have h := r.2.property
        have he := meanWeight_cons κ v (r.2.val 0) r.2.val.tail
        rw [Finsupp.cons_tail] at he
        linarith⟩⟩
    refine ⟨r', Prod.ext rfl (Subtype.ext ?_)⟩
    exact Finsupp.cons_tail _
  · intro s i hi
    exact meanTrial_eval_mem_span b hκ.le (⟨s, ⟨i, hi⟩⟩ : meanTrialIndex b κ H)
  · intro s i _ r h
    unfold trials
    rw [meanJetEval_apply, ← Finsupp.cons_tail r.2.val]
    exact meanFullJet_trial_lower r.1 h _ _
  · intro s
    let := meanJetRowsFintype (K := K) v hv (H - κ * s)
    have hd : (fun i d => trials s i (row s d)) =
        meanJetColumn (v := v) (H := H - κ * s) (w := x) (meanOrdinaryJet (K := K) a) := by
      funext i d
      unfold trials meanJetColumn
      rw [meanJetEval_apply, meanJetEval_apply]
      exact meanFullJet_trial_diag d.1 s _ _
    rw [hd]
    exact (b _).columnSpan_top

#print axioms meanTrial_span_top
end
end PiClose
