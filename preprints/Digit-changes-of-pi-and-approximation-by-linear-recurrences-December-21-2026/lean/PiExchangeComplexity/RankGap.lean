import OAI.NumberTheory.PiExponent.Jets.NormalFrameBasis
import Mathlib.Data.Finset.Sort

/-!
# Normal bases in opposite orders

For a spanning family with no mandatory column, scanning in opposite orders gives
strictly ordered pivots at every rank. This pays one factor of the comparison
constant per rank in the interpolation argument for π.
-/

namespace PiExchange

open Submodule Module OAI.PiExponent.NormalBasisRigidity

noncomputable section

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Scan an ordered finite set, retaining a column exactly when it increases the span. -/
private theorem scanSection [LinearOrder ι] (v : ι → V) (s : Finset ι) :
    ∃ A : Finset ι, A ⊆ s ∧ LinearIndepOn K v (A : Set ι) ∧
      ∀ i ∈ s, ∀ P : Submodule K V, (∀ j ∈ A, j ≤ i → v j ∈ P) → v i ∈ P := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | insert a s hmax ih =>
    obtain ⟨A, hs, hli, hpre⟩ := ih
    by_cases h : v a ∈ span K (v '' (A : Set ι))
    · refine ⟨A, hs.trans (Finset.subset_insert _ _), hli, ?_⟩
      intro i hi P hp
      rcases Finset.mem_insert.mp hi with hia | hi
      · subst i
        have hle : span K (v '' (A : Set ι)) ≤ P := by
          apply span_le.mpr
          rintro _ ⟨j, hj, rfl⟩
          exact hp j hj (hmax j (hs hj)).le
        exact hle h
      · exact hpre i hi P hp
    · refine ⟨insert a A, Finset.insert_subset_insert a hs, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact hli.insert h
      · intro i hi P hp
        rcases Finset.mem_insert.mp hi with hia | hi
        · subst i
          exact hp _ (Finset.mem_insert_self _ _) le_rfl
        · exact hpre i hi P (fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem scanBasis [LinearOrder ι] [Fintype ι] (v : ι → V)
    (hv : span K (Set.range v) = ⊤) :
    ∃ A : Finset ι, IsNormalBasis (K := K) v A ∧
      ∀ (i : ι) (P : Submodule K V), (∀ j ∈ A, j ≤ i → v j ∈ P) → v i ∈ P := by
  obtain ⟨A, _, hli, hpre⟩ := scanSection (K := K) v Finset.univ
  refine ⟨A, ⟨hli, ?_⟩, fun i => hpre i (Finset.mem_univ _)⟩
  apply top_unique
  rw [← hv]
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hpre i (Finset.mem_univ _) _ (fun j hj _ => subset_span ⟨j, hj, rfl⟩)

/-- Strict pivot ordering. If the r-th high pivot did not lie above the r-th
low pivot, all columns except that high pivot would be spanned by at most k-1
vectors. This is impossible when a basis omitting that pivot exists. -/
theorem strictPivotOrder [LinearOrder ι] [Fintype ι] (v : ι → V)
    (hv : span K (Set.range v) = ⊤)
    (hdel : ∀ i, ∃ D, IsNormalBasis (K := K) v D ∧ i ∉ D) :
    ∃ A B, ∃ hA : IsNormalBasis (K := K) v A,
      ∃ hB : IsNormalBasis (K := K) v B, ∀ i : Fin (finrank K V),
        B.orderEmbOfFin hB.card_eq i < A.orderEmbOfFin hA.card_eq i := by
  classical
  obtain ⟨B, hB, hlow⟩ := scanBasis (K := K) v hv
  have dualScan : ∃ A : Finset ι, IsNormalBasis (K := K) v A ∧
      ∀ (i : ι) (P : Submodule K V), (∀ j ∈ A, i ≤ j → v j ∈ P) → v i ∈ P :=
    scanBasis (K := K) (ι := ιᵒᵈ) v hv
  obtain ⟨A, hA, hhigh⟩ := dualScan
  refine ⟨A, B, hA, hB, ?_⟩
  let k := finrank K V
  let a : Fin k ↪o ι := A.orderEmbOfFin hA.card_eq
  let b : Fin k ↪o ι := B.orderEmbOfFin hB.card_eq
  intro i
  change b i < a i
  by_contra! hab
  let f (r : Fin k) : ι := if r < i then b r else a r
  let S := (Finset.univ.erase i).image f
  let P := span K (v '' (S : Set ι))
  have hcover (j : ι) (hj : j ≠ a i) : v j ∈ P := by
    rcases lt_or_gt_of_ne hj with hj | hj
    · apply hlow j P
      intro l hl hlj
      have hlb : l ∈ Set.range b := by
        rw [show Set.range b = (B : Set ι) from B.range_orderEmbOfFin hB.card_eq]
        exact hl
      obtain ⟨r, rfl⟩ := hlb
      have hr : r < i := b.lt_iff_lt.mp (lt_of_le_of_lt hlj (hj.trans_le hab))
      exact subset_span ⟨b r, Finset.mem_image.mpr
        ⟨r, Finset.mem_erase.mpr ⟨hr.ne, Finset.mem_univ _⟩, ite_eq_left hr⟩, rfl⟩
    · apply hhigh j P
      intro l hl hlj
      have hla : l ∈ Set.range a := by
        rw [show Set.range a = (A : Set ι) from A.range_orderEmbOfFin hA.card_eq]
        exact hl
      obtain ⟨r, rfl⟩ := hla
      have hr : i < r := a.lt_iff_lt.mp (lt_of_lt_of_le hj hlj)
      exact subset_span ⟨a r, Finset.mem_image.mpr
        ⟨r, Finset.mem_erase.mpr ⟨hr.ne', Finset.mem_univ _⟩, ite_eq_right hr.not_gt⟩, rfl⟩
  obtain ⟨D, hD, hd⟩ := hdel (a i)
  have hP : P = ⊤ := by
    apply top_unique
    rw [← hD.2]
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact hcover j (fun e => hd (e ▸ hj))
  obtain ⟨E, hES, hE⟩ := exists_normalBasis_subset v (S : Set ι) hP
  have hsmall : E.card ≤ (Finset.univ.erase i).card :=
    (Finset.card_le_card (show E ⊆ S from hES)).trans Finset.card_image_le
  have hcard : E.card = k := hE.card_eq
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hsmall
  have hi : i.val < k := i.isLt
  omega

private theorem prod_sorted [LinearOrder ι] {k : ℕ} (A : Finset ι) (h : A.card = k) (w : ι → ℝ) :
    (∏ i ∈ A, w i) = ∏ j : Fin k, w (A.orderEmbOfFin h j) := by
  calc
    _ = ∏ i ∈ Finset.univ.image (A.orderEmbOfFin h), w i := by rw [A.image_orderEmbOfFin_univ h]
    _ = _ := Finset.prod_image (A.orderEmbOfFin h).injective.injOn

/-- A comparison with one factor M per rank forces a mandatory moving column.
Only the least column can differ between the two families. -/
theorem rankGapMandatory [LinearOrder ι] [Fintype ι] (u v : ι → V)
    (hv : span K (Set.range v) = ⊤) (hv0 : ∃ i, v i ≠ 0)
    (he : ∀ i j, i < j → v j = u j)
    (w cost : ι → ℝ) (M : ℝ) (hM : 0 < M) (hc : ∀ i, 0 < cost i)
    (hg : ∀ i j, i < j → M * cost i < w j)
    (cmp : ∀ A B : Finset ι, IsNormalBasis (K := K) u A → IsNormalBasis (K := K) v B →
      (∏ j ∈ A, w j) ≤ M ^ A.card * ∏ j ∈ B, cost j) :
    ∃ i, ∀ A, IsNormalBasis (K := K) v A → i ∈ A := by
  classical
  by_contra! hnone
  obtain ⟨A, B, hA, hB, hlt⟩ := strictPivotOrder v hv hnone
  have hcoeff : Set.EqOn v u (A : Set ι) := by
    intro i hi
    have hmem : i ∈ Set.range (A.orderEmbOfFin hA.card_eq) := by
      rw [A.range_orderEmbOfFin hA.card_eq]
      exact hi
    obtain ⟨j, rfl⟩ := hmem
    exact he _ _ (hlt j)
  have hAu : IsNormalBasis (K := K) u A := by
    refine ⟨hA.1.congr hcoeff, ?_⟩
    rw [← Set.EqOn.image_eq hcoeff]
    exact hA.2
  have hpos : 0 < finrank K V := by
    obtain ⟨i, hi⟩ := hv0
    obtain ⟨D, hiD, hD⟩ := exists_normalBasis_containing v hv i hi
    rw [← hD.card_eq]
    exact Finset.card_pos.mpr ⟨i, hiD⟩
  let : Nonempty (Fin (finrank K V)) := ⟨⟨0, hpos⟩⟩
  have hcAB := cmp A B hAu hB
  rw [prod_sorted A hA.card_eq, prod_sorted B hB.card_eq, hA.card_eq] at hcAB
  apply (not_lt_of_ge hcAB)
  calc
    _ = ∏ i : Fin (finrank K V), M * cost (B.orderEmbOfFin hB.card_eq i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ < _ := Finset.prod_lt_prod_of_nonempty₀
      (fun _ _ => mul_pos hM (hc _)) (fun i _ => hg _ _ (hlt i)) Finset.univ_nonempty

private theorem mapped_ne_zero [Fintype ι] (b : Basis ι K (ι → K))
    (q : (ι → K) →ₗ[K] V) (hq0 : q ≠ 0) : ∃ i, q (b i) ≠ 0 := by
  by_contra! h
  exact hq0 (b.ext h)

theorem frameRankGap {m : ℕ} (y : K) (hy : y ≠ 0)
    (q : (Fin (m+1) → K) →ₗ[K] V) (hq : Function.Surjective q) (hq0 : q ≠ 0)
    (w cost : Fin (m+1) → ℝ) (M : ℝ) (hM : 0 < M) (hc : ∀ i, 0 < cost i)
    (hg : ∀ i j, i < j → M * cost i < w j)
    (cmp : ∀ A B : Finset (Fin (m+1)), IsNormalBasis (K := K) (fun j => q (Pi.basisFun K _ j)) A →
      IsNormalBasis (K := K) (fun j => q (frameBasis m y hy j)) B →
      (∏ j ∈ A, w j) ≤ M ^ A.card * ∏ j ∈ B, cost j) :
    (∀ t, q t = 0 → t 0 = 0) ∨ ∃ i : Fin m, ∀ t, q t = 0 → t i.succ = t 0 / y := by
  let b := frameBasis m y hy
  have hv := span_mapped_basis_eq_top b q hq
  obtain ⟨i, hi⟩ := rankGapMandatory (fun j => q (Pi.basisFun K _ j)) (fun j => q (b j))
    hv (mapped_ne_zero b q hq0) (by
      intro r s hrs
      rcases Fin.eq_zero_or_eq_succ s with h | ⟨j, rfl⟩
      · exact (not_lt_of_ge (Fin.zero_le r) (h ▸ hrs)).elim
      · rw [show b j.succ = Pi.basisFun K _ j.succ from frameBasis_succ m y hy j])
    w cost M hM hc hg cmp
  rcases Fin.eq_zero_or_eq_succ i with hi0 | ⟨j, rfl⟩
  · subst i
    left
    intro t ht
    have hz := mandatory_coordinate_eq_zero b q hv 0 hi t ht
    rw [show b = frameBasis m y hy from rfl, frameBasis_repr_zero] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hy
  · exact Or.inr ⟨j, mandatory_logarithmic_differential m y hy q hv j hi⟩

theorem ordinaryRankGap {n : ℕ}
    (q : (Fin n → K) →ₗ[K] V) (hq : Function.Surjective q) (hq0 : q ≠ 0)
    (w cost : Fin n → ℝ) (M : ℝ) (hM : 0 < M) (hc : ∀ i, 0 < cost i)
    (hg : ∀ i j, i < j → M * cost i < w j)
    (cmp : ∀ A B : Finset (Fin n), IsNormalBasis (K := K) (fun j => q (Pi.basisFun K _ j)) A →
      IsNormalBasis (K := K) (fun j => q (Pi.basisFun K _ j)) B →
      (∏ j ∈ A, w j) ≤ M ^ A.card * ∏ j ∈ B, cost j) :
    ∃ i : Fin n, ∀ t, q t = 0 → t i = 0 := by
  let b := Pi.basisFun K (Fin n)
  have hv := span_mapped_basis_eq_top b q hq
  obtain ⟨i, hi⟩ := rankGapMandatory (fun j => q (b j)) (fun j => q (b j))
    hv (mapped_ne_zero b q hq0) (fun _ _ _ => rfl) w cost M hM hc hg cmp
  refine ⟨i, ?_⟩
  intro t ht
  simpa only [b, Pi.basisFun_repr] using mandatory_coordinate_eq_zero b q hv i hi t ht

end

end PiExchange

#check PiExchange.frameRankGap
#check PiExchange.ordinaryRankGap
#print axioms PiExchange.strictPivotOrder
#print axioms PiExchange.rankGapMandatory
#print axioms PiExchange.frameRankGap
#print axioms PiExchange.ordinaryRankGap
