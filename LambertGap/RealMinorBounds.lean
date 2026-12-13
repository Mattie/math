module

public import LambertGap.RealExpansion
public import LambertGap.RealDecayExponent

@[expose] public section

/-! Signs and monomial bounds for the surviving minors. -/
namespace LambertGap

open Matrix Finset
open scoped Matrix

noncomputable section

def ContainsPrefix {r N : ℕ} (e : Fin r ↪o Fin N) (k : ℕ) : Prop :=
  ∀ i : Fin N, i.val < k → i ∈ Set.range e

theorem realMinorTerm_eq_zero_of_missing {mR mC h N : ℕ} (q : ℝ) (hr : mR ≤ N) (hc : mC ≤ N)
    (s : Fin (mC+h) → ℕ) (t : Fin (mR+h) → ℕ)
    (eR : Fin (mR+(mC+h)) ↪o Fin (mR+N)) (eC : Fin (mC+(mR+h)) ↪o Fin (mC+N))
    (hmiss : ¬(ContainsPrefix eR (mR+mC) ∧ ContainsPrefix eC (mC+mR))) :
    realMinorTerm q hr hc s t eR eC = 0 := by
  unfold realMinorTerm
  by_cases hnR : ∀ j : Fin mR, Fin.castAdd N j ∈ Set.range eR
  · by_cases hnC : ∀ j : Fin mC, Fin.castAdd N j ∈ Set.range eC
    · have hmR : ContainsPrefix eR (mR+mC) ∨ ¬ContainsPrefix eR (mR+mC) := em _
      rcases hmR with hR | hR
      · have hC : ¬ContainsPrefix eC (mC+mR) := fun hC => hmiss ⟨hR,hC⟩
        obtain ⟨k, hk⟩ := not_forall.mp hC
        have hlt : k.val < mC+mR := by
          by_contra! hn
          exact hk (fun hh => (not_lt.mpr hn hh).elim)
        have hkn : k ∉ Set.range eC := fun hh => hk (fun _ => hh)
        have hlo : mC ≤ k.val := by
          by_contra! he
          have hk' : k = Fin.castAdd N (⟨k.val,he⟩ : Fin mC) := rfl
          exact hkn (hk' ▸ hnC ⟨k.val,he⟩)
        let j : Fin mR := ⟨k.val-mC, by omega⟩
        have he : Fin.natAdd mC (Fin.castLE hr j) = k := by
          apply Fin.ext
          change mC+(k.val-mC) = k.val
          omega
        obtain ⟨i, hi⟩ := hnR j
        have hz : ((realMiddle q hr hc).submatrix (eR ∘ threeBlockIndex mR mC h)
            (eC ∘ threeBlockIndex mC mR h ∘ swapBorderBlocks mR mC h)).det = 0 := by
          apply Matrix.det_eq_zero_of_row_eq_zero ((threeBlockIndex mR mC h).symm i)
          intro u
          simp only [submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply, hi]
          apply realMiddle_zero_of_missing_row_node
          rw [he]
          exact fun hEq => hkn ⟨_,hEq⟩
        rw [hz, mul_zero, zero_mul]
      · obtain ⟨k, hk⟩ := not_forall.mp hR
        have hlt : k.val < mR+mC := by
          by_contra! hn
          exact hk (fun hh => (not_lt.mpr hn hh).elim)
        have hkn : k ∉ Set.range eR := fun hh => hk (fun _ => hh)
        have hlo : mR ≤ k.val := by
          by_contra! he
          have hk' : k = Fin.castAdd N (⟨k.val,he⟩ : Fin mR) := rfl
          exact hkn (hk' ▸ hnR ⟨k.val,he⟩)
        let j : Fin mC := ⟨k.val-mR, by omega⟩
        have he : Fin.natAdd mR (Fin.castLE hc j) = k := by
          apply Fin.ext
          change mR+(k.val-mR) = k.val
          omega
        obtain ⟨i, hi⟩ := hnC j
        let ec := (swapBorderBlocks mR mC h).trans (threeBlockIndex mC mR h)
        have hz : ((realMiddle q hr hc).submatrix (eR ∘ threeBlockIndex mR mC h)
            (eC ∘ threeBlockIndex mC mR h ∘ swapBorderBlocks mR mC h)).det = 0 := by
          apply Matrix.det_eq_zero_of_column_eq_zero (ec.symm i)
          intro u
          change realMiddle q hr hc (eR (threeBlockIndex mR mC h u)) (eC (ec (ec.symm i))) = 0
          rw [Equiv.apply_symm_apply, hi]
          apply realMiddle_zero_of_missing_column_node
          rw [he]
          exact fun hEq => hkn ⟨_,hEq⟩
        rw [hz, mul_zero, zero_mul]
    · obtain ⟨j,hj⟩ := not_forall.mp hnC
      rw [det_realOuter_eq_zero_of_missing q t eC j hj, mul_zero]
  · obtain ⟨j,hj⟩ := not_forall.mp hnR
    rw [det_realOuter_eq_zero_of_missing q s eR j hj, zero_mul, zero_mul]

theorem realMinorTerm_eq_geometric {mR mC h N : ℕ} (q : ℝ) (hr : mR ≤ N) (hc : mC ≤ N)
    (s : Fin (mC+h) → ℕ) (t : Fin (mR+h) → ℕ)
    (eR : Fin (mR+(mC+h)) ↪o Fin (mR+N)) (eC : Fin (mC+(mR+h)) ↪o Fin (mC+N))
    (hR : ContainsPrefix eR (mR+mC)) (hC : ContainsPrefix eC (mC+mR)) :
    realMinorTerm q hr hc s t eR eC =
      (Matrix.of fun (i j : Fin (mC+h)) => q^(s i*selectedNodes eR j)).det *
      (Matrix.of fun (i j : Fin h) =>
        q^(selectedNodes eR (Fin.natAdd mC i)*selectedNodes eC (Fin.natAdd mR j))).det *
      (Matrix.of fun (i j : Fin (mR+h)) => q^(t i*selectedNodes eC j)).det := by
  have hRn (j : Fin mR) : Fin.castAdd N j ∈ Set.range eR :=
    hR _ (by change j.val < mR+mC; have := j.isLt; omega)
  have hCn (j : Fin mC) : Fin.castAdd N j ∈ Set.range eC :=
    hC _ (by change j.val < mC+mR; have := j.isLt; omega)
  rw [realMinorTerm, det_realOuter_of_prefix _ _ _ hRn, det_realOuter_of_prefix _ _ _ hCn,
    det_selected_middle _ _ _ _ _ (orderedSelection_fixes_initial _ hR)
      (orderedSelection_fixes_initial _ hC)]

def realMinorSign (mR mC h : ℕ) : ℝ :=
  ((Equiv.Perm.sign (Fin.revPerm (n := mC+h)) : ℤ) : ℝ) *
  ((Equiv.Perm.sign (Fin.revPerm (n := h)) : ℤ) : ℝ) *
  ((Equiv.Perm.sign (Fin.revPerm (n := mR+h)) : ℤ) : ℝ)

theorem abs_realMinorSign (mR mC h : ℕ) : |realMinorSign mR mC h| = 1 := by
  simp only [realMinorSign, abs_mul, abs_unit_intCast, mul_one]

private theorem tailNodes_strictMono {m b h N : ℕ} (e : Fin (m+(b+h)) ↪o Fin (m+N)) :
    StrictMono (fun i : Fin h => selectedNodes e (Fin.natAdd b i)) := by
  apply (selectedNodes_strictMono e).comp
  intro i j hij
  exact Nat.add_lt_add_left hij _

theorem realMinorTerm_signed_nonneg {mR mC h N : ℕ} {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hr : mR ≤ N) (hc : mC ≤ N)
    {s : Fin (mC+h) → ℕ} {t : Fin (mR+h) → ℕ} (hs : StrictMono s) (ht : StrictMono t)
    (eR : Fin (mR+(mC+h)) ↪o Fin (mR+N)) (eC : Fin (mC+(mR+h)) ↪o Fin (mC+N)) :
    0 ≤ realMinorSign mR mC h * realMinorTerm q hr hc s t eR eC := by
  by_cases hh : ContainsPrefix eR (mR+mC) ∧ ContainsPrefix eC (mC+mR)
  · rw [realMinorTerm_eq_geometric _ _ _ _ _ _ _ hh.1 hh.2, realMinorSign]
    have h₁ := det_geometricMatrix_signed_pos hq hq1 s _ hs (selectedNodes_strictMono eR)
    have h₂ := det_geometricMatrix_signed_pos hq hq1 _ _ (tailNodes_strictMono eR)
      (tailNodes_strictMono eC)
    have h₃ := det_geometricMatrix_signed_pos hq hq1 t _ ht (selectedNodes_strictMono eC)
    apply le_of_lt
    convert mul_pos (mul_pos h₁ h₂) h₃ using 1
    ring
  · rw [realMinorTerm_eq_zero_of_missing _ _ _ _ _ _ _ hh, mul_zero]

def tailIncrement {m b h N : ℕ} (e : Fin (m+(b+h)) ↪o Fin (m+N)) (i : Fin h) : ℕ :=
  selectedNodes e (Fin.natAdd b i) - (b+i.val+1)

theorem selectedNodes_ge {m r N : ℕ} (e : Fin (m+r) ↪o Fin (m+N)) (i : Fin r) :
    i.val+1 ≤ selectedNodes e i := by
  exact Nat.succ_le_succ (le_selectedTailIndex e i)

theorem selectedNodes_tail_eq {m b h N : ℕ} (e : Fin (m+(b+h)) ↪o Fin (m+N)) (i : Fin h) :
    selectedNodes e (Fin.natAdd b i) = b+i.val+1+tailIncrement e i := by
  have h := selectedNodes_ge e (Fin.natAdd b i)
  change b+i.val+1 ≤ selectedNodes e (Fin.natAdd b i) at h
  unfold tailIncrement
  omega

private theorem mul_with_increments (a b x y : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a*b+x+y ≤ (a+x)*(b+y) := by
  have hx : x ≤ x*b := by simpa using Nat.mul_le_mul_left x hb
  have hy : y ≤ a*y := by simpa using Nat.mul_le_mul_right y ha
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

theorem abs_realMinorTerm_le {mR mC h N : ℕ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hr : mR ≤ N) (hc : mC ≤ N) {s : Fin (mC+h) → ℕ} {t : Fin (mR+h) → ℕ}
    (hs : Monotone s) (ht : Monotone t)
    (eR : Fin (mR+(mC+h)) ↪o Fin (mR+N)) (eC : Fin (mC+(mR+h)) ↪o Fin (mC+N)) :
    |realMinorTerm q hr hc s t eR eC| ≤
      (((mC+h).factorial : ℝ)*(h.factorial : ℝ)*((mR+h).factorial : ℝ)*q^(realDecayExponent s t)) *
        q^(∑ i : Fin h, tailIncrement eR i) * q^(∑ i : Fin h, tailIncrement eC i) := by
  by_cases hh : ContainsPrefix eR (mR+mC) ∧ ContainsPrefix eC (mC+mR)
  · rw [realMinorTerm_eq_geometric _ _ _ _ _ _ _ hh.1 hh.2, abs_mul, abs_mul]
    let x (i : Fin h) := selectedNodes eR (Fin.natAdd mC i)
    let y (i : Fin h) := selectedNodes eC (Fin.natAdd mR i)
    let a := ∑ i, s (Fin.rev i)*selectedNodes eR i
    let b := ∑ i : Fin h, x (Fin.rev i)*y i
    let c := ∑ i, t (Fin.rev i)*selectedNodes eC i
    have h₁ := abs_det_geometricMatrix_le hq.le hq1.le s (selectedNodes eR) hs
      (selectedNodes_strictMono eR).monotone
    have h₂ := abs_det_geometricMatrix_le hq.le hq1.le x y (tailNodes_strictMono eR).monotone
      (tailNodes_strictMono eC).monotone
    have h₃ := abs_det_geometricMatrix_le hq.le hq1.le t (selectedNodes eC) ht
      (selectedNodes_strictMono eC).monotone
    have houterR : (∑ i, s (Fin.rev i)*(i.val+1)) ≤ a := by
      apply sum_le_sum
      intro i _
      exact Nat.mul_le_mul_left _ (selectedNodes_ge eR i)
    have houterC : (∑ i, t (Fin.rev i)*(i.val+1)) ≤ c := by
      apply sum_le_sum
      intro i _
      exact Nat.mul_le_mul_left _ (selectedNodes_ge eC i)
    have hbRev : b = ∑ i : Fin h, x i*y (Fin.rev i) := by
      exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp [Fin.revPerm])
    have hinner : (∑ i : Fin h, (mC+i.val+1)*(mR+(Fin.rev i).val+1)) +
        (∑ i : Fin h, tailIncrement eR i)+(∑ i : Fin h, tailIncrement eC i) ≤ b := by
      rw [hbRev, ← Fintype.sum_equiv Fin.revPerm
        (fun i => tailIncrement eC (Fin.rev i)) (fun i => tailIncrement eC i)
        (fun _ => rfl), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply sum_le_sum
      intro i _
      dsimp [x,y]
      rw [selectedNodes_tail_eq eR i, selectedNodes_tail_eq eC (Fin.rev i)]
      exact mul_with_increments _ _ _ _ (by omega) (by omega)
    have hE : realDecayExponent s t + (∑ i : Fin h, tailIncrement eR i) +
        (∑ i : Fin h, tailIncrement eC i) ≤ a+b+c := by
      unfold realDecayExponent
      omega
    calc
      _ ≤ ((mC+h).factorial*q^a * (h.factorial*q^b)) * ((mR+h).factorial*q^c) :=
        mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)) h₃
          (abs_nonneg _) (by positivity)
      _ = ((mC+h).factorial*h.factorial*(mR+h).factorial)*q^(a+b+c) := by
        simp only [pow_add]
        ring
      _ ≤ _ := by
        simp only [pow_add] at ⊢
        let E := realDecayExponent s t + (∑ i : Fin h, tailIncrement eR i) +
          (∑ i : Fin h, tailIncrement eC i)
        have hdiff : E+(a+b+c-E) = a+b+c := Nat.add_sub_of_le hE
        have hp : q^(a+b+c) ≤ q^E := by
          conv_lhs => rw [← hdiff, pow_add]
          exact mul_le_of_le_one_right (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq1.le)
        unfold E at hp
        simp only [pow_add] at hp
        calc
          _ ≤ ((mC+h).factorial*h.factorial*(mR+h).factorial) *
              (q^(realDecayExponent s t) * q^(∑ i : Fin h, tailIncrement eR i) *
                q^(∑ i : Fin h, tailIncrement eC i)) := mul_le_mul_of_nonneg_left hp (by positivity)
          _ = _ := by ring
  · rw [realMinorTerm_eq_zero_of_missing _ _ _ _ _ _ _ hh, abs_zero]
    positivity

end

end LambertGap
