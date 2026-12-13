module

public import LambertGap.OriginBorderCost
public import LambertGap.OriginBorderReduction

@[expose] public section

/-! Apply the row expansion on each axis of a matrix with a zero corner. -/

namespace LambertGap.Origin

noncomputable section

open scoped BigOperators Matrix

variable {ι : Type*}

private abbrev OnLeft {m n : ℕ} (e : Fin m ⊕ Fin n ≃ ι) (i : ι) : Prop :=
  (e.symm i).isLeft

private def leftEquiv {m n : ℕ} (e : Fin m ⊕ Fin n ≃ ι) :
    Fin m ≃ {i // OnLeft e i} :=
  Equiv.sumIsLeft.symm.trans (e.subtypeEquiv (fun _ => by simp [OnLeft]))

@[simp] private theorem leftEquiv_val {m n : ℕ} (e : Fin m ⊕ Fin n ≃ ι) (j : Fin m) :
    (leftEquiv e j).val = e (.inl j) := rfl

private def rightEquiv {m n : ℕ} (e : Fin m ⊕ Fin n ≃ ι) :
    {i // ¬ OnLeft e i} ≃ Fin n :=
  (e.symm.subtypeEquiv (fun i => by
    cases he : e.symm i <;> simp [OnLeft, he])).trans Equiv.sumIsRight

private theorem rightEquiv_apply {m n : ℕ} (e : Fin m ⊕ Fin n ≃ ι) (i : {i // ¬ OnLeft e i}) :
    e (.inr (rightEquiv e i)) = i.val := by
  apply e.symm.injective
  obtain ⟨i, hi⟩ := i
  cases he : e.symm i with
  | inl j => exact (hi (by simp [OnLeft, he])).elim
  | inr j => simp [rightEquiv, Equiv.sumIsRight, he]

private def toRight {α : Type*} {m n : ℕ} (e : Fin m ⊕ Fin n ≃ ι)
    (f : α ↪ ι) (hf : ∀ i, ¬ OnLeft e (f i)) : α ↪ Fin n :=
  (f.codRestrict _ hf).trans (rightEquiv e).toEmbedding

private theorem toRight_apply {α : Type*} {m n : ℕ} (e : Fin m ⊕ Fin n ≃ ι)
    (f : α ↪ ι) (hf : ∀ i, ¬ OnLeft e (f i)) (i : α) :
    e (.inr (toRight e f hf i)) = f i :=
  rightEquiv_apply e ⟨f i, hf i⟩

/-- The two border products lose at most their sorted pairing costs. Every surviving
core minor uses injective selections of the original nonnegative rows and columns. -/
theorem orderTop_det_ge_of_doubleBorder {K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {h mR mC : ℕ}
    (eR : Fin mR ⊕ Fin (h + mC) ≃ ι) (eC : Fin mC ⊕ Fin (h + mR) ≃ ι)
    (s : Fin (h + mC) → ℕ) (t : Fin (h + mR) → ℕ) (hs : Monotone s) (ht : Monotone t)
    (M : Matrix ι ι (LaurentSeries K)) (N : ℤ)
    (hZero : ∀ i j, M (eR (.inl i)) (eC (.inl j)) = 0)
    (hNorth : ∀ i j, M (eR (.inl i)) (eC (.inr j)) =
      RootLocal.rationalAtRoot 0 (RatFunc.X ^ (-((i.val + 1 : ℕ) : ℤ) * (t j : ℤ))))
    (hWest : ∀ i j, M (eR (.inr i)) (eC (.inl j)) =
      RootLocal.rationalAtRoot 0 (RatFunc.X ^ (-((j.val + 1 : ℕ) : ℤ) * (s i : ℤ))))
    (hCore : ∀ (R : Fin h ↪ Fin (h + mC)) (C : Fin h ↪ Fin (h + mR)),
      (N : WithTop ℤ) ≤ (M.submatrix (fun i => eR (.inr (R i)))
        (fun j => eC (.inr (C j)))).det.orderTop) :
    ((N - (borderPairingCost s (Nat.le_add_left mC h) : ℤ) -
      (borderPairingCost t (Nat.le_add_left mR h) : ℤ) : ℤ) : WithTop ℤ) ≤ M.det.orderTop := by
  classical
  let p := OnLeft eR
  let Bₛ : ℤ := -(borderPairingCost s (Nat.le_add_left mC h) : ℤ)
  let Bₜ : ℤ := -(borderPairingCost t (Nat.le_add_left mR h) : ℤ)
  suffices ((Bₜ + (Bₛ + N) : ℤ) : WithTop ℤ) ≤ M.det.orderTop by
    have he : N - (borderPairingCost s (Nat.le_add_left mC h) : ℤ) -
        (borderPairingCost t (Nat.le_add_left mR h) : ℤ) = Bₜ + (Bₛ + N) := by
      simp only [Bₛ, Bₜ]
      ring
    rw [he]
    exact this
  apply orderTop_det_ge_of_borderReduction M p Bₜ (Bₛ + N)
  · intro choice hinj hnz
    let f : Fin mR ↪ ι := (leftEquiv eR).toEmbedding.trans ⟨choice, hinj⟩
    have hf (i : Fin mR) : ¬ OnLeft eC (f i) := by
      intro hi
      obtain ⟨j, hj⟩ := (leftEquiv eC).surjective ⟨f i, hi⟩
      have hval : eC (.inl j) = f i := congrArg Subtype.val hj
      exact hnz (leftEquiv eR i) (by
        change M (eR (.inl i)) (f i) = 0
        rw [← hval, hZero])
    let C := toRight eC f hf
    have he (i : Fin mR) :
        M (leftEquiv eR i).val (choice (leftEquiv eR i)) =
          RootLocal.rationalAtRoot 0 (RatFunc.X ^ (-((i.val + 1 : ℕ) : ℤ) * (t (C i) : ℤ))) := by
      change M (eR (.inl i)) (f i) = _
      rw [← toRight_apply eC f hf i, hNorth]
    rw [← (leftEquiv eR).prod_comp (fun i => M i.val (choice i))]
    simp_rw [he]
    rw [← map_prod]
    exact orderTop_geometric_border_product t ht (Nat.le_add_left mR h) C
  · intro choice _ hnz σ hσ
    let q (i : {i // ¬ p i}) : Prop := OnLeft eC (σ i.val)
    let A : Matrix {i // ¬ p i} {i // ¬ p i} (LaurentSeries K) :=
      (M.submatrix Subtype.val (fun j : {i // ¬ p i} => σ j.val))ᵀ
    rw [← Matrix.det_transpose]
    change ((Bₛ + N : ℤ) : WithTop ℤ) ≤ A.det.orderTop
    have hmiss (j : Fin mC) : ¬ p (σ.symm (eC (.inl j))) := by
      intro hi
      obtain ⟨i, hi'⟩ := (leftEquiv eR).surjective ⟨_, hi⟩
      have hval : eR (.inl i) = σ.symm (eC (.inl j)) := congrArg Subtype.val hi'
      have hc : choice (leftEquiv eR i) = eC (.inl j) := by
        rw [← hσ, leftEquiv_val, hval, Equiv.apply_symm_apply]
      exact hnz (leftEquiv eR i) (by rw [leftEquiv_val, hc, hZero])
    let col : Fin mC ≃ {i // q i} := Equiv.ofBijective
      (fun j => ⟨⟨σ.symm (eC (.inl j)), hmiss j⟩, by simp [q, OnLeft]⟩) (by
        constructor
        · intro j k he
          have he' := congrArg (fun i : {i // q i} => σ i.val.val) he
          simpa using he'
        · intro i
          obtain ⟨j, hj⟩ := (leftEquiv eC).surjective ⟨σ i.val.val, i.property⟩
          have hval : eC (.inl j) = σ i.val.val := congrArg Subtype.val hj
          exact ⟨j, by ext; simp [hval]⟩)
    have hcol (j : Fin mC) : σ (col j).val.val = eC (.inl j) :=
      σ.apply_symm_apply _
    apply orderTop_det_ge_of_borderReduction A q Bₛ N
    · intro choice' hinj' _
      let f : Fin mC ↪ ι :=
        (col.toEmbedding.trans ⟨choice', hinj'⟩).trans ⟨Subtype.val, Subtype.val_injective⟩
      let R := toRight eR f (fun i => (choice' (col i)).property)
      have he (i : Fin mC) :
          A (col i).val (choice' (col i)) =
            RootLocal.rationalAtRoot 0 (RatFunc.X ^ (-((i.val + 1 : ℕ) : ℤ) * (s (R i) : ℤ))) := by
        change M (f i) (σ (col i).val.val) = _
        rw [hcol, ← toRight_apply eR f (fun i => (choice' (col i)).property) i, hWest]
      rw [← col.prod_comp (fun i => A i.val (choice' i))]
      simp_rw [he]
      rw [← map_prod]
      exact orderTop_geometric_border_product s hs (Nat.le_add_left mC h) R
    · intro _ _ _ τ _
      let H := {i : {i // ¬ p i} // ¬ q i}
      have hCard : Fintype.card H = h := by
        change Fintype.card {i : {i // ¬ p i} // ¬ q i} = h
        rw [Fintype.card_subtype_compl q, ← Fintype.card_congr col,
          Fintype.card_congr (rightEquiv eR), Fintype.card_fin, Fintype.card_fin,
          Nat.add_sub_cancel]
      let fin : Fin h ≃ H := (Fintype.equivFinOfCardEq hCard).symm
      let fR : Fin h ↪ ι := fin.toEmbedding.trans
        ((⟨Subtype.val, Subtype.val_injective⟩ : H ↪ {i // ¬ p i}).trans
          (τ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩))
      let fC : Fin h ↪ ι := fin.toEmbedding.trans
        ((⟨Subtype.val, Subtype.val_injective⟩ : H ↪ {i // ¬ p i}).trans
          ((⟨Subtype.val, Subtype.val_injective⟩ : {i // ¬ p i} ↪ ι).trans σ.toEmbedding))
      let R := toRight eR fR (fun i => (τ (fin i).val).property)
      let C := toRight eC fC (fun i => (fin i).property)
      have hM :
          (A.submatrix (Subtype.val : H → {i // ¬ p i}) (fun j : H => τ j.val)).submatrix fin fin =
            (M.submatrix (fun i => eR (.inr (R i))) (fun j => eC (.inr (C j))))ᵀ := by
        apply Matrix.ext
        intro i j
        change M (fR j) (fC i) = M (eR (.inr (R j))) (eC (.inr (C i)))
        rw [show eR (.inr (R j)) = fR j from toRight_apply eR fR _ j,
          show eC (.inr (C i)) = fC i from toRight_apply eC fC _ i]
      have hh := congrArg Matrix.det hM
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_transpose] at hh
      rw [hh]
      exact hCore R C

end

end LambertGap.Origin
