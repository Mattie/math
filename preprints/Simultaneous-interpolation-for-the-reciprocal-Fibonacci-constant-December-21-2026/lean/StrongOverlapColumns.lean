module

public import StrongOverlapHoles
public import LevelAggregate

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology

def unusedDepths {n : ℕ} (z : Pick n) (right : Bool) : Finset ℕ := by
  classical
  exact (range (hiStart n)).filter fun t =>
    ¬ ∃ i ∈ divergentBand n, side (z (negRow i)) = right ∧ negExponent z i = t

theorem mem_unusedDepths {n : ℕ} {z : Pick n} {right : Bool} {t : ℕ} :
    t ∈ unusedDepths z right ↔
      t < hiStart n ∧ ¬ ∃ i ∈ divergentBand n,
        side (z (negRow i)) = right ∧ negExponent z i = t := by
  classical
  simp [unusedDepths]

def overlapHoleWeight (n t : ℕ) : ℝ := (bLevel n 0-(t:ℝ))^2/negK

theorem overlapHoleWeight_nonneg (n t : ℕ) : 0 ≤ overlapHoleWeight n t := by
  unfold overlapHoleWeight
  norm_num [negK]
  positivity

theorem overlap_low_level {n t : ℕ} (h : t < hiStart n) :
    (t:ℝ) ≤ bLevel n 0 :=
  (Nat.lt_ceil.mp h).le

theorem overlapHoleWeight_sum {n : ℕ} (S : Finset ℕ)
    (hS : ∀ s ∈ S, s < hiStart n) :
    (S.card:ℝ)^3/(3*negK)-(S.card:ℝ)^2/negK ≤ ∑ s ∈ S, overlapHoleWeight n s := by
  have hB : (hiStart n:ℝ)-1 ≤ bLevel n 0 := by
    have h := Nat.ceil_lt_add_one (bLevel_nonneg n 0)
    change (hiStart n:ℝ) < _ at h
    linarith
  have hh := overlap_square_hole_packing S (hiStart n) (bLevel n 0) hS hB
  unfold overlapHoleWeight
  rw [← sum_div]
  have hK : 0 < negK := by norm_num [negK]
  apply (le_div_iff₀ hK).mpr
  calc
    _ = (S.card:ℝ)^3/3-(S.card:ℝ)^2 := by field_simp
    _ ≤ _ := hh

theorem unusedDepths_mass {n : ℕ} (z : Pick n) :
    ∀ r : Bool, ((unusedDepths z r).card:ℝ)^3/(3*negK)-
      ((unusedDepths z r).card:ℝ)^2/negK ≤
        ∑ t ∈ unusedDepths z r, overlapHoleWeight n t :=
  fun _r => overlapHoleWeight_sum _ (fun _ ht => (mem_unusedDepths.mp ht).1)

theorem unused_left_diag {n : ℕ} (z : Pick n) {t : Fin (jetLength n)}
    (ht : (t:ℕ) ∈ unusedDepths z false) :
    ¬ (side (z (negRow (.inr t))) = false ∧ negExponent z (.inr t) = (t:ℕ)) := by
  intro h
  exact (mem_unusedDepths.mp ht).2 ⟨.inr t, inr_mem_disjSum.mpr (mem_univ _), h⟩

theorem overlapHoleWeight_right_le_tax {n t : ℕ} (ht : t < hiStart n)
    (hn : bLevel n 0 ≤ negK/2*n) :
    overlapHoleWeight n t ≤ tax n t :=
  overlap_tax_lower (overlap_low_level ht) hn

theorem overlap_bLevel_bound {n : ℕ} (hn : 0 < n) :
    bLevel n 0 ≤ negK/2*n := by
  have h := negCount_bound n
  have hJ : (jetLength n:ℝ) ≤ n := by exact_mod_cast jetLength_le n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold bLevel negK
  simp only [Nat.cast_zero,mul_zero,sub_zero]
  apply max_le (by positivity)
  linarith

end FibFrame.Gates
