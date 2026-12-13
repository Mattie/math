module

public import LambertGap.Cutoff
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Relating lattice-residue counts to the scaled collision integral. -/
namespace LambertGap.Cutoff

open Finset intervalIntegral

private theorem ceil_div_eq_on_unit_cell (A r e : ℤ) (he : 0 < e) {z : ℝ}
    (hl : (r : ℝ) ≤ z) (hu : z < (r : ℝ) + 1) :
    ⌈((A : ℝ)-z)/(e : ℝ)⌉ = ⌈((A : ℝ)-r)/(e : ℝ)⌉ := by
  let c := ⌈((A : ℝ)-r)/(e : ℝ)⌉
  have hc : (c : ℝ)-1 < ((A : ℝ)-r)/(e : ℝ) ∧
      ((A : ℝ)-r)/(e : ℝ) ≤ c := Int.ceil_eq_iff.mp rfl
  have he0 : 0 < (e : ℝ) := by exact_mod_cast he
  have hlo := (lt_div_iff₀ he0).mp hc.1
  have hhi := (div_le_iff₀ he0).mp hc.2
  have hn : (c-1)*e < A-r := by exact_mod_cast hlo
  have hn' : (c-1)*e+1 ≤ A-r := by omega
  have hc' : ((c : ℝ)-1)*e+1 ≤ (A : ℝ)-r := by exact_mod_cast hn'
  apply Int.ceil_eq_iff.mpr
  exact ⟨(lt_div_iff₀ he0).mpr (by linarith), (div_le_iff₀ he0).mpr (by linarith)⟩

/-- For integral endpoints the ceiling difference counts the exact congruence class. -/
theorem intervalCount_eq_card_residue (a b e r : ℤ) (hab : a ≤ b)
    (he : 0 < e) (hr₀ : 0 ≤ r) (hr : r < e) :
    intervalCount a b e r = (((Ico a b).filter fun i => i % e = r).card : ℤ) := by
  let l := ⌈((a : ℝ)-r)/e⌉
  let u := ⌈((b : ℝ)-r)/e⌉
  have he0 : 0 < (e : ℝ) := by exact_mod_cast he
  have hlu : l ≤ u := Int.ceil_mono (div_le_div_of_nonneg_right
    (sub_le_sub_right (by exact_mod_cast hab) _) he0.le)
  have hmem (j : ℤ) : j ∈ Ico l u ↔ r+e*j ∈ Ico a b := by
    simp only [mem_Ico, l, u, Int.ceil_le, Int.lt_ceil]
    rw [div_le_iff₀ he0, lt_div_iff₀ he0]
    constructor
    · intro ⟨hl, hu⟩
      have hl' : a-r ≤ j*e := by exact_mod_cast hl
      have hu' : j*e < b-r := by exact_mod_cast hu
      constructor <;> nlinarith only [hl', hu']
    · intro ⟨hl, hu⟩
      have hl' : a-r ≤ j*e := by nlinarith only [hl]
      have hu' : j*e < b-r := by nlinarith only [hu]
      exact ⟨by exact_mod_cast hl', by exact_mod_cast hu'⟩
  have hc : (Ico l u).card = ((Ico a b).filter fun i => i % e = r).card := by
    apply card_bij (fun j _ => r+e*j)
    · intro j hj
      exact mem_filter.mpr ⟨(hmem j).mp hj, by
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr₀ hr]⟩
    · intro j _ k _ h
      have hh : e*j = e*k := add_left_cancel h
      exact mul_left_cancel₀ he.ne' hh
    · intro i hi
      obtain ⟨hi, hm⟩ := mem_filter.mp hi
      have heq : r+e*(i/e) = i := by
        rw [← hm, Int.emod_add_mul_ediv]
      exact ⟨i/e, (hmem _).mpr (by rw [heq]; exact hi), heq⟩
  change u - l = _
  rw [← hc, Int.card_Ico_of_le l u hlu]

/-- Inside a sampling cell the scaled interval count equals the integral
unscaled count at its left endpoint. -/
theorem intervalCount_scaled_eq_of_mem_cell {H : ℝ} (hH : 0 < H) (a b r e : ℤ) (he : 0 < e)
    {z : ℝ} (hl : (r : ℝ)/H ≤ z) (hu : z < ((r : ℝ)+1)/H) :
    intervalCount ((a : ℝ)/H) ((b : ℝ)/H) ((e : ℝ)/H) z =
      intervalCount a b e r := by
  have hel : 0 < (e : ℝ) := by exact_mod_cast he
  have aux (x : ℤ) : ((x : ℝ)/H-z)/((e : ℝ)/H) = ((x : ℝ)-z*H)/(e : ℝ) := by
    field_simp
  unfold intervalCount
  rw [aux, aux, ceil_div_eq_on_unit_cell _ _ _ he ((div_le_iff₀ hH).mp hl)
    ((lt_div_iff₀ hH).mp hu), ceil_div_eq_on_unit_cell _ _ _ he ((div_le_iff₀ hH).mp hl)
    ((lt_div_iff₀ hH).mp hu)]

/-- Integrating over the residue circle gives the sum of the collision costs,
with one interval of width one over the scale per integer residue. -/
theorem integral_scaled_two_intervals {H : ℝ} (hH : 0 < H) (a b c d : ℤ)
    {e : ℕ} (he : 0 < e) :
    (∫ z in (0 : ℝ)..(e : ℝ)/H, (collisionCost
      (intervalCount ((a : ℝ)/H) ((b : ℝ)/H) ((e : ℝ)/H) z +
       intervalCount ((c : ℝ)/H) ((d : ℝ)/H) ((e : ℝ)/H) z) : ℝ)) =
    (∑ r ∈ range e, (collisionCost (intervalCount a b e r + intervalCount c d e r) : ℝ)) / H := by
  let f := fun z => (collisionCost
    (intervalCount ((a : ℝ)/H) ((b : ℝ)/H) ((e : ℝ)/H) z +
      intervalCount ((c : ℝ)/H) ((d : ℝ)/H) ((e : ℝ)/H) z) : ℝ)
  let x := fun k : ℕ => (k : ℝ)/H
  let v := fun r : ℕ => (collisionCost (intervalCount a b e r + intervalCount c d e r) : ℝ)
  have hcell (r : ℕ) : Set.EqOn f (fun _ => v r) (Set.Ioo (x r) (x (r+1))) := by
    intro z hz
    have hl : (r : ℝ)/H ≤ z := hz.1.le
    have hu : z < ((r : ℝ)+1)/H := by simpa only [x, Nat.cast_add, Nat.cast_one] using hz.2
    have he' : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he
    obtain h1 := intervalCount_scaled_eq_of_mem_cell hH a b (r : ℤ) (e : ℤ) he' (by simpa using hl)
      (by simpa using hu)
    obtain h2 := intervalCount_scaled_eq_of_mem_cell hH c d (r : ℤ) (e : ℤ) he' (by simpa using hl)
      (by simpa using hu)
    simpa [f, v] using congrArg (fun n : ℤ => (collisionCost n : ℝ)) (congrArg₂ Int.add h1 h2)
  have hx (r : ℕ) : x r ≤ x (r+1) := by
    unfold x
    gcongr
    exact Nat.le_succ _
  have hi (r : ℕ) : IntervalIntegrable f MeasureTheory.volume (x r) (x (r+1)) :=
    (intervalIntegrable_congr_uIoo (Set.uIoo_of_le (hx r) ▸ hcell r)).mpr intervalIntegrable_const
  have hs := sum_integral_adjacent_intervals (n := e) (a := x) (fun r _ => hi r)
  change (∫ z in 0..x e, f z) = (∑ r ∈ range e, v r) / H
  rw [show (0 : ℝ) = x 0 by simp [x], ← hs]
  simp_rw [integral_congr_Ioo_of_le (hx _) (hcell _), integral_const]
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro r _
  simp only [smul_eq_mul, x]
  push_cast
  ring

end LambertGap.Cutoff
