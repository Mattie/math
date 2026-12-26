import UpperSimplex
import UpperBudget

open scoped BigOperators
open OAI.PiExponent OAI.PiExponent.MatrixTranslation

namespace PiClose

theorem sq_deficit_le_two_simplex {m : ℕ} (x w : Fin m → ℝ) (B A : ℝ)
    (hw : ∀ i, 0 < w i) :
    (∑ g ∈ transverseIndices x B, (max (A - transverseWeight w g) 0) ^ 2) ≤
      2 * ((realWeightedSimplex (Fin.cons 1 (Fin.cons 1 w)) A).card : ℝ) := by
  classical
  let S := transverseIndices x B
  let S' := S.filter (fun g => transverseWeight w g ≤ A)
  let Q := fun g => unweightedSimplex 2 ⌊A - transverseWeight w g⌋₊
  have hS' : (∑ g ∈ S, (max (A - transverseWeight w g) 0) ^ 2) =
      ∑ g ∈ S', (max (A - transverseWeight w g) 0) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro g hg hnot
    have hn : A < transverseWeight w g := by
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨hg, le_of_not_gt hn⟩)
    simp [max_eq_right (sub_nonpos.mpr hn.le)]
  have hpoint (g : Fin m →₀ ℕ) (hg : g ∈ S') :
      (max (A - transverseWeight w g) 0) ^ 2 ≤ 2 * ((Q g).card : ℝ) := by
    let t := A - transverseWeight w g
    have ht : 0 ≤ t := sub_nonneg.mpr (Finset.mem_filter.mp hg).2
    have hf : t ≤ (⌊t⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one t).le
    have hsq := pow_le_pow_left₀ ht hf 2
    have hmul := mul_nonneg (show 0 ≤ (⌊t⌋₊ : ℝ) + 1 by positivity) (show (0 : ℝ) ≤ 1 by norm_num)
    change (max t 0) ^ 2 ≤ 2 * ((unweightedSimplex 2 ⌊t⌋₊).card : ℝ)
    rw [max_eq_left ht, card_unweightedSimplex, Nat.cast_choose_two]
    push_cast
    nlinarith only [hsq, hmul]
  let F : (Σ _ : Fin m →₀ ℕ, Fin 2 → ℕ) → Fin (m + 2) → ℕ :=
    fun p => Fin.cons (p.2 0) (Fin.cons (p.2 1) (fun i => p.1 i))
  have hcard : (S'.sigma Q).card ≤ (realWeightedSimplex (Fin.cons 1 (Fin.cons 1 w)) A).card := by
    apply Finset.card_le_card_of_injOn F
    · intro p hp
      obtain ⟨hg, hd⟩ := Finset.mem_sigma.mp hp
      have ht : 0 ≤ A - transverseWeight w p.1 := sub_nonneg.mpr (Finset.mem_filter.mp hg).2
      have hdeg := mem_unweightedSimplex.mp hd
      have hd' := (Nat.le_floor_iff ht).mp hdeg
      simp only [Fin.sum_univ_two, Nat.cast_add] at hd'
      have hpos : ∀ i, 0 < (Fin.cons 1 (Fin.cons 1 w) : Fin (m + 2) → ℝ) i := by
        intro i
        refine Fin.cases (by simp) (fun j => ?_) i
        refine Fin.cases (by simp) (fun k => ?_) j
        simpa using hw k
      apply (mem_realWeightedSimplex hpos).mpr
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [F, Fin.cons_zero, Fin.cons_succ, one_mul]
      change (p.2 0 : ℝ) + ((p.2 1 : ℝ) + transverseWeight w p.1) ≤ A
      linarith
    · intro p hp q hq he
      have hbase : p.1 = q.1 := by
        ext i
        exact congrFun he i.succ.succ
      cases p with
      | mk p z =>
        cases q with
        | mk q y =>
          change p = q at hbase
          subst q
          congr 1
          funext i
          fin_cases i
          · exact congrFun he 0
          · exact congrFun he (Fin.succ 0)
  rw [hS']
  calc
    _ ≤ ∑ g ∈ S', 2 * ((Q g).card : ℝ) := Finset.sum_le_sum hpoint
    _ = 2 * ((S'.sigma Q).card : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)

end PiClose

