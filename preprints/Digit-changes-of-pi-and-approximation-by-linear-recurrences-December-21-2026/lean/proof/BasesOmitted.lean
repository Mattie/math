import JetsRankCuts

namespace PiClose

open scoped BigOperators

variable {m K : ℕ} {x u : Fin m → ℚ} {c w κ : ℚ}

theorem bases_u_pos (h : ProductGap m K x u c) (i : Fin m) : 0 < u i := by
  have hh : 0 < c * u i := zero_lt_one.trans (h.ratio i)
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h.slope_pos.le hn)) hh

theorem bases_gap (h : ProductGap m K x u c) (i j : Fin m) (hij : j.val = i.val + 1) :
    c * u i * x i ≤ x j := by
  have hi : i.val < m - 1 := by have hj := j.isLt; omega
  exact h.gaps ⟨i.val, hi⟩ i j rfl hij

def basesPrefix {m : ℕ} (j : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => i.val < j)

theorem bases_prefix_weight (h : ProductGap m K x u c) (hf : ProductFullVolume m K x u w κ c)
    (j : Fin m) :
    (c * κ) * (∏ i ∈ basesPrefix j.val, c * u i) ≤ x j := by
  classical
  suffices haux : ∀ n (hn : n < m), (c * κ) * (∏ i ∈ basesPrefix n, c * u i) ≤ x ⟨n, hn⟩ by
    exact haux j.val j.isLt
  intro n
  induction n with
  | zero =>
      intro hn
      simpa [basesPrefix] using hf.first ⟨0, hn⟩ rfl
  | succ n ih =>
      intro hn
      let i : Fin m := ⟨n, by omega⟩
      have hsplit : (basesPrefix (n + 1) : Finset (Fin m)) = insert i (basesPrefix n) := by
        ext a
        simp only [basesPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i]
        omega
      have hi : i ∉ basesPrefix n := by simp [basesPrefix, i]
      rw [hsplit, Finset.prod_insert hi]
      calc
        _ = (c * u i) * ((c * κ) * ∏ a ∈ basesPrefix n, c * u a) := by ring
        _ ≤ (c * u i) * x i := mul_le_mul_of_nonneg_left (ih i.isLt)
          (zero_lt_one.trans (h.ratio i)).le
        _ ≤ _ := bases_gap h i ⟨n + 1, hn⟩ rfl

noncomputable def basesExtraWeight (u x : Fin m → ℚ) (κ : ℚ) (I : Finset (Fin m)) : ℚ :=
  if h : (Finset.univ \ I).Nonempty then
    u ((Finset.univ \ I).max' h) * x ((Finset.univ \ I).max' h)
  else κ

theorem basesExtraWeight_pos (h : ProductGap m K x u c) (hf : ProductFullVolume m K x u w κ c)
    (I : Finset (Fin m)) : 0 < basesExtraWeight u x κ I := by
  unfold basesExtraWeight
  split_ifs with hI
  · exact mul_pos (bases_u_pos h _) (h.weight_pos _)
  · exact hf.κ_pos

theorem bases_omitted_weight (h : ProductGap m K x u c) (hf : ProductFullVolume m K x u w κ c)
    (I : Finset (Fin m)) :
    (∏ i ∈ Finset.univ \ I, c * u i) ≤ basesExtraWeight u x κ I / κ := by
  classical
  let J := Finset.univ \ I
  by_cases hJ : J.Nonempty
  · let l := J.max' hJ
    have hl : l ∈ J := Finset.max'_mem J hJ
    have hs : J.erase l ⊆ basesPrefix l.val := by
      intro i hi
      have him := Finset.mem_of_mem_erase hi
      have hil : i < l := lt_of_le_of_ne (Finset.le_max' J i him) (Finset.ne_of_mem_erase hi)
      simpa [basesPrefix] using hil
    have hprod : (∏ i ∈ J.erase l, c * u i) ≤ ∏ i ∈ basesPrefix l.val, c * u i :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hs (fun i _ => (zero_lt_one.trans (h.ratio i)).le)
        (fun i _ _ => (h.ratio i).le)
    have hprod' := mul_le_mul_of_nonneg_left hprod (mul_pos h.slope_pos hf.κ_pos).le
    have hstep := hprod'.trans (bases_prefix_weight h hf l)
    have he : basesExtraWeight u x κ I = u l * x l := dite_eq_left hJ
    change (∏ i ∈ J, c * u i) ≤ _
    rw [he, ← Finset.prod_erase_mul _ _ hl]
    apply (le_div_iff₀ hf.κ_pos).mpr
    calc
      _ = u l * ((c * κ) * ∏ i ∈ J.erase l, c * u i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep (bases_u_pos h l).le
  · have he : basesExtraWeight u x κ I = κ := dite_eq_right hJ
    have hz : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    change (∏ i ∈ J, c * u i) ≤ _
    rw [hz, Finset.prod_empty, he, div_self hf.κ_pos.ne']

end PiClose


