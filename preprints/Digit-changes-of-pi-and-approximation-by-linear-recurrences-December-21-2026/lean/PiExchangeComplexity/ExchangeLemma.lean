import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Basis exchange with one exceptional, least-weight direction. -/
namespace PiExchange
open Finset Submodule Module
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def BasisSet (K : Type*) [Field K] [Module K V] (v : Fin n → V) (A : Finset (Fin n)) : Prop :=
  LinearIndepOn K v (A : Set (Fin n)) ∧ span K (v '' (A : Set (Fin n))) = ⊤

private theorem size {v : Fin n → V} {A : Finset (Fin n)} (h : BasisSet K v A) :
    A.card = finrank K V := by
  let b : Basis A K V := Basis.mk (v := fun i : A => v i) h.1 (by
    have he : Set.range (fun i : A => v i) = v '' (A : Set (Fin n)) := by ext; simp
    rw [he, h.2])
  exact (finrank_eq_card_finset_basis b).symm

private theorem extendBasis {v : Fin n → V} {S T : Finset (Fin n)}
    (li : LinearIndepOn K v (S : Set (Fin n))) (st : S ⊆ T)
    (sp : span K (v '' (T : Set (Fin n))) = ⊤) :
    ∃ C, S ⊆ C ∧ C ⊆ T ∧ BasisSet K v C := by
  classical
  have sub : (S : Set (Fin n)) ⊆ T := st
  refine ⟨(li.extend sub).toFinset, fun _ h => Set.mem_toFinset.mpr (li.subset_extend sub h),
    fun _ h => li.extend_subset sub (Set.mem_toFinset.mp h), ?_, ?_⟩
  · rw [Set.coe_toFinset]; exact li.linearIndepOn_extend sub
  · rw [Set.coe_toFinset, li.span_image_extend_eq_span_image sub, sp]

structure Ratio (w cost : Fin n → ℝ) (M R : ℝ) : Prop where
  oneM : 1 ≤ M
  oneR : 1 ≤ R
  pos : ∀ i, 0 < w i
  bound : ∀ i, 0 < cost i ∧ cost i ≤ R * w i
  gap : ∀ j i, j < i → M * R ^ n * w j < w i

variable {w cost : Fin n → ℝ} {M R : ℝ}

private theorem monoW (r : Ratio w cost M R) : Monotone w := by
  intro i j h
  rcases h.eq_or_lt with h|h
  · exact h ▸ le_rfl
  exact (le_mul_of_one_le_left (r.pos i).le
    (one_le_mul_of_one_le_of_one_le r.oneM (one_le_pow₀ r.oneR))).trans (r.gap i j h).le

private theorem complete {m : ℕ} {u v : Fin (m+1) → V} {w : Fin (m+1) → ℝ}
    (pos : ∀ i, 0 < w i) (hw : Monotone w) (eq : ∀ i, i ≠ 0 → v i = u i)
    {A C : Finset (Fin (m+1))} (ha : BasisSet K u A) (hc : BasisSet K v C) :
    ∃ D, BasisSet K u D ∧ ∏ i ∈ C, w i ≤ ∏ i ∈ D, w i := by
  have li0 : LinearIndepOn K v (↑(C.erase 0) : Set (Fin (m+1))) :=
    hc.1.mono fun _ h => (mem_erase.mp h).2
  have li : LinearIndepOn K u (↑(C.erase 0) : Set (Fin (m+1))) :=
    li0.congr (fun i hi => eq i (mem_erase.mp hi).1)
  have sp : span K (u '' (↑(univ : Finset (Fin (m+1))) : Set _)) = ⊤ :=
    top_unique (ha.2.ge.trans (span_mono (Set.image_mono (subset_univ A))))
  obtain ⟨D, hs, _, hd⟩ := extendBasis li (subset_univ _) sp
  refine ⟨D, hd, ?_⟩
  have he := (size hd).trans (size hc).symm
  by_cases h : 0 ∈ C
  · have hcard := card_erase_add_one h
    obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card
      (show (C.erase 0).card < D.card by omega)
    have hiD := eq_of_subset_of_card_le (insert_subset hi hs)
      (by rw [card_insert_of_notMem hn]; omega)
    rw [← hiD, prod_insert hn, ← mul_prod_erase C w h]
    exact mul_le_mul_of_nonneg_right (hw (Fin.zero_le _)) (prod_pos fun j _ => pos j).le
  · rw [erase_eq_of_notMem h] at hs
    rw [eq_of_subset_of_card_le hs he.le]

theorem frameExchange {m : ℕ} (u v : Fin (m+1) → V) {w cost : Fin (m+1) → ℝ}
    (eq : ∀ i, i ≠ 0 → v i = u i) (r : Ratio w cost M R)
    (cmp : ∀ A B, BasisSet K u A → BasisSet K v B →
      (∏ j ∈ A, w j) ≤ M * ∏ j ∈ B, cost j)
    (A B : Finset (Fin (m+1))) (ha : BasisSet K u A) (hb : BasisSet K v B)
    (i : Fin (m+1)) (ia : i ∈ A) (ib : i ∉ B)
    (high : ∀ j, i < j → (j ∈ A ↔ j ∈ B)) : False := by
  have e := (size ha).trans (size hb).symm
  have hi : i ≠ 0 := by
    intro h
    have sub : B ⊆ A := fun j hj =>
      (high j (lt_of_le_of_ne (h.symm ▸ Fin.zero_le _) (fun he => ib (he ▸ hj)))).mpr hj
    exact ib ((eq_of_subset_of_card_le sub e.le).symm ▸ ia)
  let S := insert i (B.filter (i < ·))
  have sa : S ⊆ A := insert_subset ia fun j hj =>
    (high j (mem_filter.mp hj).2).mpr (mem_filter.mp hj).1
  have li : LinearIndepOn K v (↑S : Set _) := by
    have li0 : LinearIndepOn K u (↑S : Set (Fin (m+1))) := ha.1.mono fun _ h => sa h
    apply li0.congr
    intro j hj
    apply (eq j ?_).symm
    rcases mem_insert.mp hj with rfl|hj
    · exact hi
    · exact ne_of_gt ((Fin.zero_le i).trans_lt (mem_filter.mp hj).2)
  have st : S ⊆ insert i B := insert_subset (mem_insert_self ..)
    ((filter_subset _ _).trans (subset_insert ..))
  have sp : span K (v '' (↑(insert i B) : Set _)) = ⊤ :=
    top_unique (hb.2.ge.trans (span_mono (Set.image_mono (subset_insert ..))))
  obtain ⟨C, sc, ct, hc⟩ := extendBasis li st sp
  have ec := (size hc).trans (size hb).symm
  obtain ⟨j, hj, jC⟩ := exists_mem_notMem_of_card_lt_card
    (show C.card < (insert i B).card by rw [card_insert_of_notMem ib, ec]; omega)
  have ji : j ≠ i := fun h => jC (sc (mem_insert.mpr (.inl h)))
  have jb := (mem_insert.mp hj).resolve_left ji
  have lt : j < i := lt_of_not_ge fun h => jC (sc (mem_insert.mpr
    (.inr (mem_filter.mpr ⟨jb, lt_of_le_of_ne h ji.symm⟩))))
  have sub : C ⊆ insert i (B.erase j) := by
    intro k hk
    rcases mem_insert.mp (ct hk) with h|h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨fun e => jC (e ▸ hk), h⟩))
  have ce := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem (fun h => ib (mem_erase.mp h).2), card_erase_add_one jb, ec])
  obtain ⟨D, hd, dw⟩ := complete r.pos (monoW r) eq ha hc
  have p : 0 < ∏ j ∈ B.erase j, w j := prod_pos fun j _ => r.pos j
  apply (not_lt_of_ge (cmp D B hd hb))
  refine lt_of_lt_of_le ?_ dw
  calc
    _ ≤ M * ∏ k ∈ B, (R * w k) := mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun k _ => (r.bound k).1.le) (fun k _ => (r.bound k).2))
      (zero_le_one.trans r.oneM)
    _ ≤ M * R ^ (m+1) * ∏ k ∈ B, w k := by
      rw [prod_mul_distrib, prod_const, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ r.oneR (by simpa using card_le_univ B)) (zero_le_one.trans r.oneM))
        (prod_pos fun k _ => r.pos k).le
    _ < ∏ k ∈ C, w k := by
      rw [ce, prod_insert (fun h => ib (mem_erase.mp h).2), ← mul_prod_erase B w jb, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (r.gap j i lt) p

theorem ordinaryExchange (u : Fin n → V) (r : Ratio w cost M R)
    (cmp : ∀ A B, BasisSet K u A → BasisSet K u B →
      (∏ j ∈ A, w j) ≤ M * ∏ j ∈ B, cost j)
    (A B : Finset (Fin n)) (ha : BasisSet K u A) (hb : BasisSet K u B)
    (i : Fin n) (ia : i ∈ A) (ib : i ∉ B)
    (high : ∀ j, i < j → (j ∈ A ↔ j ∈ B)) : False := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact frameExchange u u (fun _ _ => rfl) r cmp A B ha hb i ia ib high

end PiExchange
