import MeanGreedy
import JetsInterpolation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PiClose

open scoped BigOperators
open Set Submodule

noncomputable section

variable {ι 𝕜 V : Type*} [LinearOrder ι] [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The descending greedy basis is the ascending basis in the opposite order. -/
abbrev IsDescendingGreedyBasis (v : ι → V) (s e : Finset ι) :=
  IsGreedyBasis (K := 𝕜) (ι := ιᵒᵈ) v s e

theorem IsDescendingGreedyBasis.suffix_span {v : ι → V} {s e : Finset ι}
    (he : IsDescendingGreedyBasis (𝕜 := 𝕜) v s e) (i : ι) :
    columnSpan (K := 𝕜) v (e.filter (i < ·)) = columnSpan v (s.filter (i < ·)) := by
  let p (j : ιᵒᵈ) : Prop := i < OrderDual.ofDual j
  let : DecidablePred p := fun j => inferInstanceAs (Decidable (i < OrderDual.ofDual j))
  exact he.span_filter p (by
    intro a b hab hb
    exact lt_trans hb hab)

omit [LinearOrder ι] in
theorem greedy_finrank {v : ι → V} {b : Finset ι}
    (hb : LinearIndepOn 𝕜 v (b : Set ι)) :
    Module.finrank 𝕜 (columnSpan (K := 𝕜) v b) = b.card := by
  have hr : v '' (b : Set ι) = Set.range (fun i : b => v i.1) := by
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j.1, j.2, rfl⟩
  rw [columnSpan, hr]
  exact (finrank_span_eq_card (show LinearIndependent 𝕜 (fun i : b => v i.1) from hb)).trans
    (Fintype.card_coe b)

theorem prefix_sup_suffix (v : ι → V) (s : Finset ι) (i : ι) :
    columnSpan (K := 𝕜) v (s.filter (· ≤ i)) ⊔ columnSpan (K := 𝕜) v (s.filter (i < ·)) =
      columnSpan (K := 𝕜) v s := by
  classical
  rw [columnSpan, columnSpan, ← Submodule.span_union, ← Set.image_union]
  congr 2
  ext j
  simp only [Set.mem_union, Finset.mem_coe, Finset.mem_filter]
  rcases le_or_gt j i with h | h <;> simp [h]

theorem greedy_cut_rank {v : ι → V} {s b e : Finset ι}
    (hb : IsGreedyBasis (K := 𝕜) v s b)
    (he : IsDescendingGreedyBasis (𝕜 := 𝕜) v s e) (i : ι) :
    (e.filter (· ≤ i)).card +
      Module.finrank 𝕜 ↥(columnSpan (K := 𝕜) v (s.filter (· ≤ i)) ⊓
        columnSpan (K := 𝕜) v (s.filter (i < ·))) = (b.filter (· ≤ i)).card := by
  classical
  have hbspan := hb.span_filter (· ≤ i) (fun _ _ hij hj => (le_of_lt hij).trans hj)
  have hespan := IsDescendingGreedyBasis.suffix_span he i
  have hp := greedy_finrank (hb.indep.mono
    (show (↑(b.filter (· ≤ i)) : Set ι) ⊆ b from Finset.filter_subset _ _))
  have hs := greedy_finrank (ι := ι) (he.indep.mono
    (show (↑(e.filter (i < ·)) : Set ι) ⊆ e from Finset.filter_subset _ _))
  have ht := greedy_finrank (ι := ι) he.indep
  rw [hbspan] at hp
  rw [hespan] at hs
  have hespant : columnSpan (K := 𝕜) v e = columnSpan v s := he.span_eq
  rw [hespant] at ht
  have hpart : (e.filter (· ≤ i)).card + (e.filter (i < ·)).card = e.card := by
    simpa only [not_le] using Finset.card_filter_add_card_filter_not (s := e) (p := (· ≤ i))
  let P := columnSpan (K := 𝕜) v (s.filter (· ≤ i))
  let Q := columnSpan (K := 𝕜) v (s.filter (i < ·))
  have : FiniteDimensional 𝕜 P := FiniteDimensional.span_of_finite 𝕜 (Set.Finite.image _ (Finset.finite_toSet _))
  have : FiniteDimensional 𝕜 Q := FiniteDimensional.span_of_finite 𝕜 (Set.Finite.image _ (Finset.finite_toSet _))
  have hr := Submodule.finrank_sup_add_finrank_inf_eq P Q
  change Module.finrank 𝕜 ↥(columnSpan (K := 𝕜) v (s.filter (· ≤ i)) ⊔
    columnSpan (K := 𝕜) v (s.filter (i < ·))) + _ = _ at hr
  rw [prefix_sup_suffix, ht, hp, hs] at hr
  change _ + Module.finrank 𝕜 ↥(P ⊓ Q) = _
  omega

theorem greedy_cut_rank_pos_of_skipped {v : ι → V} {s e : Finset ι}
    (he : IsDescendingGreedyBasis (𝕜 := 𝕜) v s e) {i : ι}
    (his : i ∈ s) (hie : i ∉ e) (hv : v i ≠ 0) :
    0 < Module.finrank 𝕜 ↥(columnSpan (K := 𝕜) v (s.filter (· ≤ i)) ⊓
        columnSpan (K := 𝕜) v (s.filter (i < ·))) := by
  classical
  let P := columnSpan (K := 𝕜) v (s.filter (· ≤ i))
  let Q := columnSpan (K := 𝕜) v (s.filter (i < ·))
  have : FiniteDimensional 𝕜 P := FiniteDimensional.span_of_finite 𝕜 (Set.Finite.image _ (Finset.finite_toSet _))
  have : FiniteDimensional 𝕜 (P ⊓ Q : Submodule 𝕜 V) :=
    Submodule.finiteDimensional_of_le (show P ⊓ Q ≤ P from inf_le_left)
  apply (Module.finrank_pos_iff_of_free 𝕜 ↥(P ⊓ Q)).mpr
  have hvq : v i ∈ Q := by
    change v i ∈ columnSpan (K := 𝕜) v (s.filter (i < ·))
    rw [← IsDescendingGreedyBasis.suffix_span he i]
    exact he.skip i his hie
  have hv' : v i ∈ P ⊓ Q :=
    ⟨column_mem_columnSpan v (Finset.mem_filter.mpr ⟨his, le_rfl⟩), hvq⟩
  exact ⟨⟨v i, hv'⟩, 0, fun h => hv (congrArg Subtype.val h)⟩

private theorem sum_log_of_differences {m : ℕ}
    (ℓ : ℕ → ℝ) (δ : Fin m → ℝ)
    (hδ : ∀ i : Fin m, δ i = ℓ (i.val + 1) - ℓ i.val)
    (s : Finset (Fin m)) :
    ∑ j ∈ s, ℓ j.val =
      (s.card : ℝ) * ℓ 0 + ∑ i : Fin m, ((s.filter (i < ·)).card : ℝ) * δ i := by
  classical
  have hstep (n : ℕ) (hn : n ≤ m) :
      ℓ n = ℓ 0 + ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.val < n), δ i := by
    induction n with
    | zero => simp
    | succ n ih =>
      let i : Fin m := ⟨n, by omega⟩
      have heq : (Finset.univ : Finset (Fin m)).filter (fun j => j.val < n + 1) =
          insert i (Finset.univ.filter (fun j => j.val < n)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [Fin.ext_iff]
        change j.val < n + 1 ↔ j.val = n ∨ j.val < n
        omega
      have hi : i ∉ (Finset.univ : Finset (Fin m)).filter (fun j => j.val < n) := by simp [i]
      rw [heq, Finset.sum_insert hi, hδ]
      have hn' := ih (by omega : n ≤ m)
      change ℓ (n + 1) = ℓ 0 + (ℓ (n + 1) - ℓ n + _)
      linarith
  calc
    _ = ∑ j ∈ s, (ℓ 0 + ∑ i : Fin m, if i < j then δ i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hstep j.val j.isLt.le, Finset.sum_filter]
      rfl
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_comm]
      simp only [nsmul_eq_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Weight exchange between the two greedy coordinate bases. -/
theorem greedy_weight_ratio {m : ℕ} {v : Fin m → V} {s b e : Finset (Fin m)}
    (hb : IsGreedyBasis (K := 𝕜) v s b)
    (he : IsDescendingGreedyBasis (𝕜 := 𝕜) v s e)
    (hv : ∀ i ∈ s, v i ≠ 0)
    (x g : Fin m → ℝ) (hx : ∀ i, 0 < x i) (hg : ∀ i, 1 ≤ g i)
    (hgap : ∀ i j : Fin m, j.val = i.val + 1 → g i * x i ≤ x j) :
    (∏ i ∈ s \ e, g i) ≤ (∏ i ∈ e, x i) / ∏ i ∈ b, x i := by
  classical
  let ℓ (k : ℕ) : ℝ :=
    if hk : k < m then Real.log (x ⟨k, hk⟩)
    else if hm : 0 < m then Real.log (x ⟨m - 1, by omega⟩) else 0
  let δ (i : Fin m) := ℓ (i.val + 1) - ℓ i.val
  have hbase : b.card = e.card := by
    have heq : columnSpan (K := 𝕜) v e = columnSpan v s := he.span_eq
    rw [← greedy_finrank hb.indep, ← greedy_finrank (ι := Fin m) he.indep, hb.span_eq, heq]
  let r (i : Fin m) : ℕ :=
    Module.finrank 𝕜 ↥(columnSpan (K := 𝕜) v (s.filter (· ≤ i)) ⊓
      columnSpan (K := 𝕜) v (s.filter (i < ·)))
  have hsuffix (i : Fin m) : (b.filter (i < ·)).card + r i = (e.filter (i < ·)).card := by
    have hr := greedy_cut_rank hb he i
    have hbpart : (b.filter (· ≤ i)).card + (b.filter (i < ·)).card = b.card := by
      simpa only [not_le] using Finset.card_filter_add_card_filter_not (s := b) (p := (· ≤ i))
    have hepart : (e.filter (· ≤ i)).card + (e.filter (i < ·)).card = e.card := by
      simpa only [not_le] using Finset.card_filter_add_card_filter_not (s := e) (p := (· ≤ i))
    change _ + r i = _ at hr
    omega
  have hlogx (i : Fin m) : ℓ i.val = Real.log (x i) := by simp [ℓ, i.isLt]
  have hlogg (i : Fin m) : 0 ≤ Real.log (g i) := Real.log_nonneg (hg i)
  have hstep (i : Fin m) (hi : i.val + 1 < m) : Real.log (g i) ≤ δ i := by
    let j : Fin m := ⟨i.val + 1, hi⟩
    have hgap' := hgap i j rfl
    have hp : 0 < g i := lt_of_lt_of_le (by norm_num) (hg i)
    have hle := Real.log_le_log (mul_pos hp (hx i)) hgap'
    rw [Real.log_mul hp.ne' (hx i).ne'] at hle
    have hj : ℓ (i.val + 1) = Real.log (x j) := hlogx j
    dsimp [δ]
    rw [hj, hlogx]
    linarith
  have hδ (i : Fin m) : 0 ≤ δ i := by
    by_cases hi : i.val + 1 < m
    · exact (hlogg i).trans (hstep i hi)
    · have hval : i.val = m - 1 := by omega
      have hlast : ℓ (i.val + 1) = Real.log (x i) := by
        simp only [ℓ, dite_eq_right hi, dite_eq_left (Nat.zero_lt_of_lt i.isLt)]
        exact congrArg (fun j => Real.log (x j)) (Fin.ext hval.symm)
      simp [δ, hlast, hlogx]
  have hmiss (i : Fin m) (hi : i ∈ s \ e) : i.val + 1 < m := by
    by_contra hn
    obtain ⟨his, hie⟩ := Finset.mem_sdiff.mp hi
    have hf : e.filter (i < ·) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hji
      have hj := j.isLt
      have hji' : i.val < j.val := hji
      omega
    have hskip : v i ∈ columnSpan (K := 𝕜) v (e.filter (i < ·)) := he.skip i his hie
    apply hv i his
    simpa [hf, columnSpan] using hskip
  have hle : ∑ i ∈ s \ e, Real.log (g i) ≤ ∑ i : Fin m, (r i : ℝ) * δ i := by
    calc
      _ ≤ ∑ i ∈ s \ e, (r i : ℝ) * δ i := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨his, hie⟩ := Finset.mem_sdiff.mp hi
        have hr : (1 : ℝ) ≤ r i := by
          exact_mod_cast greedy_cut_rank_pos_of_skipped he his hie (hv i his)
        exact (hstep i (hmiss i hi)).trans (by simpa using mul_le_mul_of_nonneg_right hr (hδ i))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (hδ i))
  apply (Real.log_le_log_iff (Finset.prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (hg i))
    (div_pos (Finset.prod_pos fun i _ => hx i) (Finset.prod_pos fun i _ => hx i))).mp
  rw [Real.log_div (Finset.prod_pos fun i _ => hx i).ne' (Finset.prod_pos fun i _ => hx i).ne',
    Real.log_prod (fun i _ => (hx i).ne'), Real.log_prod (fun i _ => (hx i).ne'),
    Real.log_prod (fun i _ => (lt_of_lt_of_le (by norm_num) (hg i)).ne')]
  simp_rw [← hlogx]
  rw [sum_log_of_differences ℓ δ (fun _ => rfl) e,
    sum_log_of_differences ℓ δ (fun _ => rfl) b, hbase, add_sub_add_left_eq_sub]
  rw [← Finset.sum_sub_distrib]
  convert hle using 1
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun n : ℕ => (n : ℝ)) (hsuffix i)
  push_cast at h
  have h' := congrArg (fun z : ℝ => z * δ i) h
  simp only [add_mul] at h'
  linarith

end

end PiClose
