module

public import LambertGap.RealMinorBounds

@[expose] public section

/-! Uniform lower and upper bounds for the real truncated determinants. -/
namespace LambertGap

open Matrix Finset Filter
open scoped Matrix Topology

noncomputable section

private theorem eq_of_eq_tailIncrement {m b h N : ℕ}
    {e f : Fin (m+(b+h)) ↪o Fin (m+N)}
    (he : ContainsPrefix e (m+b)) (hf : ContainsPrefix f (m+b))
    (ht : ∀ i, tailIncrement e i = tailIncrement f i) : e = f := by
  ext i
  by_cases hi : i.val < m+b
  · rw [orderedSelection_fixes_initial _ he _ hi, orderedSelection_fixes_initial _ hf _ hi]
  · let j : Fin h := ⟨i.val-(m+b), by have := i.isLt; omega⟩
    have hji : i = Fin.natAdd m (Fin.natAdd b j) := by
      apply Fin.ext
      change i.val = m+(b+(i.val-(m+b)))
      omega
    rw [hji, select_natAdd, select_natAdd]
    have heq : selectedNodes e (Fin.natAdd b j) = selectedNodes f (Fin.natAdd b j) := by
      rw [selectedNodes_tail_eq, selectedNodes_tail_eq, ht]
    change (selectedTailIndex e (Fin.natAdd b j)).val + 1 =
      (selectedTailIndex f (Fin.natAdd b j)).val + 1 at heq
    simp only [Fin.val_natAdd]
    omega

private theorem tailIncrement_lt {m b h N : ℕ}
    (e : Fin (m+(b+h)) ↪o Fin (m+N)) (i : Fin h) : tailIncrement e i < N+1 := by
  have hn := (selectedTailIndex e (Fin.natAdd b i)).isLt
  unfold tailIncrement
  change (selectedTailIndex e (Fin.natAdd b i)).val+1-(b+i.val+1) < N+1
  omega

private theorem sum_tailIncrements_le {α : Type*} [Fintype α] {m b h N : ℕ}
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (e : α → (Fin (m+(b+h)) ↪o Fin (m+N))) (hinj : Function.Injective e) :
    letI := Classical.propDecidable
    (∑ a : α, if ContainsPrefix (e a) (m+b) then q^(∑ i, tailIncrement (e a) i) else 0) ≤
      ((1-q)⁻¹)^h := by
  classical
  let S := (univ : Finset α).filter fun a => ContainsPrefix (e a) (m+b)
  let f := fun a (i : Fin h) => (⟨tailIncrement (e a) i, tailIncrement_lt (e a) i⟩ : Fin (N+1))
  let g := fun k : Fin h → Fin (N+1) => q^(∑ i, (k i).val)
  have hf : Set.InjOn f S := by
    intro a ha b hb hab
    apply hinj
    exact eq_of_eq_tailIncrement (mem_filter.mp ha).2 (mem_filter.mp hb).2
      (fun i => congrArg Fin.val (congrFun hab i))
  have hgeom : (∑ k : Fin (N+1), q^k.val) ≤ (1-q)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range, ← tsum_geometric_of_lt_one hq hq1]
    exact (summable_geometric_of_lt_one hq hq1).sum_le_tsum _ (fun i _ => pow_nonneg hq _)
  rw [← sum_filter]
  change ∑ a ∈ S, g (f a) ≤ _
  calc
    _ = ∑ k ∈ S.image f, g k := (sum_image hf).symm
    _ ≤ ∑ k : Fin h → Fin (N+1), g k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pow_nonneg hq _)
    _ = ∑ k : Fin h → Fin (N+1), ∏ i, q^(k i).val := by
      simp only [g, prod_pow_eq_pow_sum]
    _ = ∏ _ : Fin h, ∑ j : Fin (N+1), q^j.val :=
      (Fintype.prod_sum (fun (_ : Fin h) (j : Fin (N+1)) => q^j.val)).symm
    _ = (∑ j : Fin (N+1), q^j.val)^h := by simp
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hq _) hgeom _

theorem OrderedMinor.embedding_injective {r N : ℕ} :
    Function.Injective (OrderedMinor.embedding (r := r) (N := N)) := by
  intro s t h
  apply Subtype.ext
  have he := congrArg (fun e : Fin r ↪o Fin N => Set.range e) h
  change Set.range (s.val.orderEmbOfFin s.property) =
    Set.range (t.val.orderEmbOfFin t.property) at he
  rw [range_orderEmbOfFin, range_orderEmbOfFin] at he
  exact Finset.coe_injective he

private def OrderedMinor.initial {r N : ℕ} (hle : r ≤ N) : OrderedMinor r N :=
  ⟨univ.map (Fin.castLEOrderEmb hle).toEmbedding, by simp⟩

private theorem OrderedMinor.initial_embedding {r N : ℕ} (hle : r ≤ N) :
    (OrderedMinor.initial hle).embedding = Fin.castLEOrderEmb hle := by
  symm
  unfold OrderedMinor.embedding
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact mem_map.mpr ⟨i, mem_univ _, rfl⟩

private theorem containsPrefix_of_initial {r N k : ℕ} (e : Fin r ↪o Fin N)
    (he : ∀ i, (e i).val = i.val) (hk : k ≤ r) : ContainsPrefix e k := by
  intro i hi
  refine ⟨⟨i.val,hi.trans_le hk⟩, Fin.ext ?_⟩
  exact he _

private theorem selectedNodes_initial {m r N : ℕ} (e : Fin (m+r) ↪o Fin (m+N))
    (he : ∀ i, (e i).val = i.val) (i : Fin r) : selectedNodes e i = i.val+1 := by
  rw [selectedNodes, he]
  change m+i.val-m+1 = i.val+1
  omega

def minimalRealTerm {mR mC h : ℕ} (q : ℝ) (s : Fin (mC+h) → ℕ)
    (t : Fin (mR+h) → ℕ) : ℝ :=
  (Matrix.of fun (i j : Fin (mC+h)) => q^(s i*(j.val+1))).det *
    (Matrix.of fun (i j : Fin h) => q^((mC+i.val+1)*(mR+j.val+1))).det *
    (Matrix.of fun (i j : Fin (mR+h)) => q^(t i*(j.val+1))).det

private theorem minimalRealTerm_ne_zero {mR mC h : ℕ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {s : Fin (mC+h) → ℕ} {t : Fin (mR+h) → ℕ} (hs : StrictMono s) (ht : StrictMono t) :
    minimalRealTerm q s t ≠ 0 := by
  have inc {r : ℕ} (a : ℕ) : StrictMono (fun i : Fin r => a+i.val+1) := by
    intro i j hij
    exact Nat.add_lt_add_right (Nat.add_lt_add_left hij a) 1
  have h₁ := det_geometricMatrix_signed_pos hq hq1 s _ hs (inc 0)
  have h₂ := det_geometricMatrix_signed_pos (n := h) hq hq1 _ _ (inc mC) (inc mR)
  have h₃ := det_geometricMatrix_signed_pos hq hq1 t _ ht (inc 0)
  simp only [Nat.zero_add] at h₁ h₃
  unfold minimalRealTerm
  exact mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul h₁.ne') (right_ne_zero_of_mul h₂.ne'))
    (right_ne_zero_of_mul h₃.ne')

private theorem initial_minors_eq_minimalRealTerm {mR mC h N : ℕ} (q : ℝ)
    (hr : mR ≤ N) (hc : mC ≤ N) (s : Fin (mC+h) → ℕ) (t : Fin (mR+h) → ℕ)
    (eR : Fin (mR+(mC+h)) ↪o Fin (mR+N)) (eC : Fin (mC+(mR+h)) ↪o Fin (mC+N))
    (hR : ∀ i, (eR i).val = i.val) (hC : ∀ i, (eC i).val = i.val) :
    realMinorTerm q hr hc s t eR eC = minimalRealTerm q s t := by
  rw [realMinorTerm_eq_geometric _ _ _ _ _ _ _
    (containsPrefix_of_initial _ hR (by omega)) (containsPrefix_of_initial _ hC (by omega))]
  simp only [minimalRealTerm, selectedNodes_initial _ hR, selectedNodes_initial _ hC, Fin.val_natAdd]

private theorem abs_sum_realMinorTerm {mR mC h N : ℕ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hr : mR ≤ N) (hc : mC ≤ N) {s : Fin (mC+h) → ℕ} {t : Fin (mR+h) → ℕ}
    (hs : StrictMono s) (ht : StrictMono t) :
    let u := realShapeCast mR mC h
    let f (d : OrderedMinor (mR+(mC+h)) (mC+N)) (c : OrderedMinor (mR+(mC+h)) (mR+N)) :=
      realMinorTerm q hr hc s t c.embedding (u.symm.toOrderEmbedding.trans d.embedding)
    |∑ d, ∑ c, f d c| = ∑ d, ∑ c, |f d c| := by
  intro u f
  let σ := realMinorSign mR mC h
  have hpos (d c) : 0 ≤ σ*f d c := realMinorTerm_signed_nonneg hq hq1 hr hc hs ht _ _
  have habs : |σ| = 1 := abs_realMinorSign _ _ _
  have h (d c) : |f d c| = σ*f d c := by
    rw [← one_mul |f d c|, ← habs, ← abs_mul, abs_of_nonneg (hpos d c)]
  calc
    _ = |σ*(∑ d, ∑ c, f d c)| := by rw [abs_mul, habs, one_mul]
    _ = |∑ d, ∑ c, σ*f d c| := by simp only [mul_sum]
    _ = _ := by
      rw [abs_of_nonneg (sum_nonneg fun d _ => sum_nonneg fun c _ => hpos d c)]
      simp_rw [h]

/-- The nonzero summand from the two smallest lists gives a lower bound
independent of the truncation length. The factorials and geometric sums give
the upper bound. -/
theorem abs_truncatedBordered_bounds {mR mC h N : ℕ} {p : ℝ} (hp : 1 < p)
    {s : Fin (mC+h) → ℕ} {t : Fin (mR+h) → ℕ} (hs : StrictMono s) (ht : StrictMono t)
    (hNR : mC+h ≤ N) (hNC : mR+h ≤ N)
    (e : Fin mR ⊕ Fin (mC+h) ≃ Fin (mR+(mC+h)))
    (f : Fin mC ⊕ Fin (mR+h) ≃ Fin (mR+(mC+h))) :
    let D := (Matrix.of fun i j => truncatedBorderedEntry p
      (Origin.signedLabels e s i) (Origin.signedLabels f t j) N).det
    let q := p⁻¹
    |minimalRealTerm q s t| ≤ |D| ∧
      |D| ≤ ((mC+h).factorial : ℝ) * (h.factorial : ℝ) * ((mR+h).factorial : ℝ) *
        q^(realDecayExponent s t) * ((1-q)⁻¹)^(h+h) := by
  classical
  dsimp only
  let q := p⁻¹
  have hq : 0 < q := inv_pos.mpr (by linarith)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hp
  have hr : mR ≤ N := by omega
  have hc : mC ≤ N := by omega
  rw [abs_truncatedBordered_eq_sum_minors p s t hr hc e f, abs_sum_realMinorTerm hq hq1 hr hc hs ht]
  let u := realShapeCast mR mC h
  let eC := fun d : OrderedMinor (mR+(mC+h)) (mC+N) =>
    u.symm.toOrderEmbedding.trans d.embedding
  let r0 : OrderedMinor (mR+(mC+h)) (mR+N) := OrderedMinor.initial (by omega)
  let c0 : OrderedMinor (mR+(mC+h)) (mC+N) := OrderedMinor.initial (by omega)
  let term := fun d c => |realMinorTerm q hr hc s t (OrderedMinor.embedding c) (eC d)|
  constructor
  · have hmin : term c0 r0 = |minimalRealTerm q s t| := by
      unfold term
      rw [initial_minors_eq_minimalRealTerm _ _ _ _ _ _ _ (by
        intro i
        simp only [r0, OrderedMinor.initial_embedding]
        rfl) (by
        intro i
        simp only [eC, c0, OrderedMinor.initial_embedding]
        rfl)]
    rw [← hmin]
    exact (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ r0)).trans
      (single_le_sum (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ c0))
  · let gR := fun c : OrderedMinor (mR+(mC+h)) (mR+N) =>
      if ContainsPrefix c.embedding (mR+mC) then q^(∑ i, tailIncrement c.embedding i) else 0
    let gC := fun d => if ContainsPrefix (eC d) (mC+mR) then q^(∑ i, tailIncrement (eC d) i) else 0
    let B := ((mC+h).factorial : ℝ)*(h.factorial : ℝ)*((mR+h).factorial : ℝ)*q^(realDecayExponent s t)
    have heC : Function.Injective eC := by
      intro d d' hh
      apply OrderedMinor.embedding_injective
      ext i
      have hh' := congrArg (fun a : Fin (mC+(mR+h)) ↪o Fin (mC+N) => a (u i)) hh
      apply congrArg Fin.val
      simpa [eC] using hh'
    have hSumR := sum_tailIncrements_le hq.le hq1 OrderedMinor.embedding OrderedMinor.embedding_injective
      (m := mR) (b := mC) (h := h) (N := N)
    have hSumC := sum_tailIncrements_le hq.le hq1 eC heC
    have hgC (d) : 0 ≤ gC d := by unfold gC; split <;> positivity
    have hb : 0 ≤ B := by unfold B; positivity
    calc
      _ ≤ ∑ d, ∑ c, B*gR c*gC d := by
        apply sum_le_sum
        intro d _
        apply sum_le_sum
        intro c _
        change term d c ≤ _
        by_cases hR : ContainsPrefix c.embedding (mR+mC) <;>
          by_cases hC : ContainsPrefix (eC d) (mC+mR)
        · simpa only [gR, gC, ite_eq_left hR, ite_eq_left hC] using
            abs_realMinorTerm_le hq hq1 hr hc hs.monotone ht.monotone c.embedding (eC d)
        all_goals
          unfold term
          rw [realMinorTerm_eq_zero_of_missing _ _ _ _ _ _ _ (by simp [hR, hC]), abs_zero]
          simp [gR, gC, hR, hC]
      _ = B*(∑ c, gR c)*(∑ d, gC d) := by simp only [mul_sum, sum_mul]
      _ ≤ B*((1-q)⁻¹)^h*((1-q)⁻¹)^h :=
        mul_le_mul (mul_le_mul_of_nonneg_left hSumR hb) hSumC
          (sum_nonneg fun _ _ => hgC _) (by positivity)
      _ = _ := by unfold B q; rw [pow_add]; ring

/-- Real-axis nonvanishing and the uniform decay bound after taking the limit
of the square truncations. -/
theorem realBorderedDeterminant_bounds {mR mC h : ℕ} {p : ℝ} (hp : 1 < p)
    {s : Fin (mC+h) → ℕ} {t : Fin (mR+h) → ℕ} (hs : StrictMono s) (ht : StrictMono t)
    (e : Fin mR ⊕ Fin (mC+h) ≃ Fin (mR+(mC+h)))
    (f : Fin mC ⊕ Fin (mR+h) ≃ Fin (mR+(mC+h))) :
    let D := (Matrix.of fun i j => borderedEntry p (lambertValue p)
      (Origin.signedLabels e s i) (Origin.signedLabels f t j)).det
    let q := p⁻¹
    D ≠ 0 ∧
      |D| ≤ ((mC+h).factorial : ℝ)*(h.factorial : ℝ)*((mR+h).factorial : ℝ) *
        q^(realDecayExponent s t) * ((1-q)⁻¹)^(h+h) := by
  dsimp only
  let a := Origin.signedLabels e s
  let b := Origin.signedLabels f t
  have hlim := (tendsto_truncatedBorderedDeterminant hp a b).abs
  have he : ∀ᶠ N : ℕ in atTop, mC+h ≤ N ∧ mR+h ≤ N := by
    filter_upwards [eventually_ge_atTop (mC+h), eventually_ge_atTop (mR+h)] with N hn hm
    exact ⟨hn,hm⟩
  have hlow := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (he.mono (fun N hN => (abs_truncatedBordered_bounds (N := N) hp hs ht hN.1 hN.2 e f).1))
  have hup := le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (he.mono (fun N hN => (abs_truncatedBordered_bounds (N := N) hp hs ht hN.1 hN.2 e f).2))
  have hq := inv_pos.mpr (show 0 < p by linarith)
  have hq1 := inv_lt_one_of_one_lt₀ hp
  exact ⟨abs_pos.mp ((abs_pos.mpr (minimalRealTerm_ne_zero hq hq1 hs ht)).trans_le hlow), hup⟩

end

end LambertGap
