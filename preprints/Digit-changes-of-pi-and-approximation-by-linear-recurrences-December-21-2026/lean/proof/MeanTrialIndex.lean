import MeanTrialCoeffs

namespace PiClose

noncomputable section

open scoped BigOperators

variable {m K : ℕ} {a : Fin m → ℂ} {v x : Fin m → ℚ}

theorem meanWeight_cons (κ : ℚ) (v : Fin m → ℚ) (s : ℕ) (β : Fin m →₀ ℕ) :
    jetWeight (Fin.cases κ v) (Finsupp.cons s β) = κ * s + jetWeight v β := by
  rw [meanCons_eq_lift, jetWeight_lift]

def meanTrialIndex (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    (κ H : ℚ) :=
  Σ s : ℕ, ↥(b (H - κ * s)).columns

def meanTrialRowEquiv (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    (κ H : ℚ) :
    meanTrialIndex b κ H ≃ JetRows K (Fin.cases κ v) H :=
  (Equiv.sigmaCongrRight fun s : ℕ => (b (H - κ * s)).rowEquiv.symm).trans
    { toFun := fun q => ⟨q.2.1, ⟨Finsupp.cons q.1 q.2.2.val, by
          rw [meanWeight_cons]
          linarith [q.2.2.property]⟩⟩
      invFun := fun r => ⟨r.2.val 0, ⟨r.1, ⟨r.2.val.tail, by
          have h := r.2.property
          have he := meanWeight_cons κ v (r.2.val 0) r.2.val.tail
          rw [Finsupp.cons_tail] at he
          linarith⟩⟩⟩
      left_inv := by
        rintro ⟨s, j, β, hβ⟩
        simp
      right_inv := by
        rintro ⟨j, β, hβ⟩
        simp [Finsupp.cons_tail] }

def meanTrialExp (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    (κ H : ℚ) : meanTrialIndex b κ H ↪ MeanExp (Fin.cases κ x) where
  toFun q := MeanExp.ofExponent (Finsupp.cons q.1 q.2.val.exponent)
  inj' := by
    rintro ⟨s, α, hα⟩ ⟨t, β, hβ⟩ h
    have he := congrArg MeanExp.exponent h
    change Finsupp.cons s α.exponent = Finsupp.cons t β.exponent at he
    have hst := congrArg (fun e : Fin (m + 1) →₀ ℕ => e 0) he
    simp at hst
    subst t
    have hαβ : α = β := by
      have hh := congrArg Finsupp.tail he
      simp only [Finsupp.tail_cons] at hh
      exact hh
    subst β
    rfl

instance meanTrialIndexFintype
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    (κ H : ℚ) [Fintype (JetRows K (Fin.cases κ v) H)] :
    Fintype (meanTrialIndex b κ H) :=
  Fintype.ofEquiv _ (meanTrialRowEquiv b κ H).symm

def meanTrialFinset (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    (κ H : ℚ) [Fintype (JetRows K (Fin.cases κ v) H)] : Finset (MeanExp (Fin.cases κ x)) :=
  Finset.univ.map (meanTrialExp b κ H)

theorem meanTrialFinset_card (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    (κ H : ℚ) [Fintype (JetRows K (Fin.cases κ v) H)] :
    (meanTrialFinset b κ H).card = Fintype.card (JetRows K (Fin.cases κ v) H) := by
  unfold meanTrialFinset
  rw [Finset.card_map, Finset.card_univ]
  exact Fintype.card_congr (meanTrialRowEquiv b κ H)

theorem meanTrialExp_mem (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v x H)
    {κ H : ℚ} [Fintype (JetRows K (Fin.cases κ v) H)] (q : meanTrialIndex b κ H) :
    meanTrialExp b κ H q ∈ meanTrialFinset b κ H :=
  Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩

theorem MeanCutoffBasis.columnSpan_top {n K : ℕ} {v w : Fin n → ℚ}
    {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}
    {H : ℚ} [Fintype (JetRows K v H)] (b : MeanCutoffBasis J v w H) :
    columnSpan (K := ℂ) (meanJetColumn (v := v) (H := H) J) b.columns = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_columnSpan b.indep, b.columns_card, Module.finrank_pi]

end

end PiClose

