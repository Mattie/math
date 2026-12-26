import MeanOrderBounds

namespace PiClose

noncomputable section

private def meanFiberSublevelEquiv {A : Type*} (f : A → ℕ) (k : ℕ) :
    {a : A // f a = k} ≃ {a : {a : A // f a < k + 1} // ¬ f a.val < k} where
  toFun a := ⟨⟨a.val, by rw [a.property]; omega⟩, by rw [a.property]; omega⟩
  invFun a := ⟨a.val.val, by have h₁ := a.val.property; have h₂ := a.property; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def meanSublevelStepEquiv {A : Type*} (f : A → ℕ) (k : ℕ) :
    {a : A // f a < k} ⊕ {a : A // f a = k} ≃ {a : A // f a < k + 1} :=
  (Equiv.sumCongr
    ({ toFun := fun a => ⟨⟨a.val, by have h := a.property; omega⟩, a.property⟩
       invFun := fun a => ⟨a.val.val, a.property⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
      {a : A // f a < k} ≃ {a : {a : A // f a < k + 1} // f a.val < k})
    (meanFiberSublevelEquiv f k)).trans (Equiv.sumCompl _)

@[instance_reducible] private def meanFiberFintype {A : Type*} (f : A → ℕ) (k : ℕ)
    [Fintype {a : A // f a < k + 1}] : Fintype {a : A // f a = k} :=
  Fintype.ofEquiv _ (meanFiberSublevelEquiv f k).symm

/-- Equal finite strict sublevel counts for integer-valued orders give equal multiplicities. -/
theorem mean_exists_orderEquiv {A B : Type*} (f : A → ℕ) (g : B → ℕ)
    [∀ k, Fintype {a : A // f a < k}] [∀ k, Fintype {b : B // g b < k}]
    (h : ∀ k, Fintype.card {a : A // f a < k} = Fintype.card {b : B // g b < k}) :
    ∃ e : A ≃ B, ∀ a, g (e a) = f a := by
  classical
  let fib (k : ℕ) : {a : A // f a = k} ≃ {b : B // g b = k} := by
    let := meanFiberFintype f k
    let := meanFiberFintype g k
    have hf := Fintype.card_congr (meanSublevelStepEquiv f k)
    have hg := Fintype.card_congr (meanSublevelStepEquiv g k)
    simp only [Fintype.card_sum] at hf hg
    exact Fintype.equivOfCardEq (by linarith [h k, h (k + 1)])
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fib).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun a => (fib (f a) ⟨a, rfl⟩).property⟩

variable {n K : ℕ} {v w : Fin n → ℚ} {a : Fin n → ℂ}

private def ordinarySublevelEquiv {D : ℕ} {u : Fin n → ℕ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 ≤ v i) (hK : 0 < K) (hw : ∀ i, 0 < w i)
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v w H) (k : ℕ) :
    {d : MeanExp w // meanOrderIndex a K v D u d < k} ≃
      {r : Fin K × (Fin n →₀ ℕ) // Finsupp.weight u r.2 < k} := by
  let H : ℚ := (k : ℚ) / D
  have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
  refine (Equiv.subtypeEquivRight (fun d => ?_)).trans
    ((b H).rowEquiv.symm.trans
      { toFun := fun r => ⟨(r.1, r.2.val), ?_⟩
        invFun := fun r => ⟨r.val.1, ⟨r.val.2, ?_⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  · rw [meanOrderIndex_columns_iff hD hu hv hK hw]
    dsimp only [H]
    rw [div_lt_div_iff_of_pos_right hDQ]
    exact_mod_cast Iff.rfl
  · have hr := r.2.property
    simp only [jetWeight_lattice hD hu, H, div_lt_div_iff_of_pos_right hDQ] at hr
    exact_mod_cast hr
  · dsimp only [H]
    rw [jetWeight_lattice hD hu, div_lt_div_iff_of_pos_right hDQ]
    exact_mod_cast r.property

/-- A bijection realizing the manuscript's equality of ordinary order multisets. -/
theorem meanOrdinary_orderEquiv {D : ℕ} {u : Fin n → ℕ}
    (hD : 0 < D) (hu : ∀ i, v i = (u i : ℚ) / (D : ℚ))
    (hv : ∀ i, 0 ≤ v i) (hK : 0 < K) (hw : ∀ i, 0 < w i)
    (b : ∀ H : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) a) v w H) :
    ∃ e : MeanExp w ≃ Fin K × (Fin n →₀ ℕ),
      ∀ d, meanOrder a K v D u d = jetWeight v (e d).2 := by
  classical
  let sub := ordinarySublevelEquiv hD hu hv hK hw b
  let (k : ℕ) : Fintype {d : MeanExp w // meanOrderIndex a K v D u d < k} :=
    Fintype.ofEquiv ↥(b ((k : ℚ) / D)).columns
      (Equiv.subtypeEquivRight (fun d => by
        rw [meanOrderIndex_columns_iff hD hu hv hK hw]
        have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
        rw [div_lt_div_iff_of_pos_right hDQ]
        exact_mod_cast Iff.rfl)).symm
  let (k : ℕ) : Fintype {r : Fin K × (Fin n →₀ ℕ) // Finsupp.weight u r.2 < k} :=
    Fintype.ofEquiv _ (sub k)
  obtain ⟨e, he⟩ := mean_exists_orderEquiv (meanOrderIndex a K v D u)
    (fun r : Fin K × (Fin n →₀ ℕ) => Finsupp.weight u r.2)
    (fun k => Fintype.card_congr (sub k))
  refine ⟨e, fun d => ?_⟩
  rw [jetWeight_lattice hD hu, meanOrder, he]

end

end PiClose

