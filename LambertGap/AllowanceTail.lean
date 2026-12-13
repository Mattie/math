module

public import LambertGap.CyclotomicGrowth
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-! Uniform small-order bounds for the signed cyclotomic allowances. -/
namespace LambertGap.RootLocal

open Finset
open scoped BigOperators

private theorem card_residue_le {ι : Type*} [Fintype ι] (labels : ι → ℤ)
    (hinj : Function.Injective labels) (a b e r : ℕ)
    (hl : ∀ i, -(a : ℤ) ≤ labels i) (hu : ∀ i, labels i + a ≤ (b : ℤ)) :
    (univ.filter fun i => labels i % (e : ℤ) = r).card ≤ b / e + 1 := by
  classical
  let u := fun i => (labels i + a).toNat
  let f := fun i => u i / e
  have hq (i : ι) : (u i : ℤ) = labels i + a :=
    Int.toNat_of_nonneg (by have := hl i; omega)
  have hqle (i : ι) : f i ≤ b / e := by
    have hh := hu i
    rw [← hq] at hh
    exact Nat.div_le_div_right (by exact_mod_cast hh)
  have hcard := card_le_card_of_injOn f
    (s := univ.filter fun i => labels i % (e : ℤ) = r) (t := range (b/e+1))
    (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hqle i))) (by
      intro i hi j hj hij
      apply hinj
      have hmi := (mem_filter.mp hi).2
      have hmj := (mem_filter.mp hj).2
      have hm : (labels i+a) % (e : ℤ) = (labels j+a) % (e : ℤ) := by
        rw [Int.add_emod, Int.add_emod (labels j), hmi, hmj]
      rw [← hq i, ← hq j, ← Int.natCast_mod, ← Int.natCast_mod] at hm
      have hmod : u i % e = u j % e := by exact_mod_cast hm
      have h1 := Nat.mod_add_div (u i) e
      have h2 := Nat.mod_add_div (u j) e
      change u i / e = u j / e at hij
      rw [hij, hmod, h2] at h1
      have hcast := congrArg (fun v : ℕ => (v : ℤ)) h1
      rw [hq, hq] at hcast
      omega)
  simpa only [card_range] using hcard

private theorem collisionCount_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (labels : ι → ℤ) (hinj : Function.Injective labels) (a b e : ℕ) (he : 0 < e)
    (hl : ∀ i, -(a : ℤ) ≤ labels i) (hu : ∀ i, labels i + a ≤ (b : ℤ)) :
    collisionCount labels e ≤ (b/e + 1) * Fintype.card ι := by
  classical
  unfold collisionCount
  let f := fun i => labels i % (e : ℤ)
  let g := fun i => (f i).toNat
  have hmatch (i : ι) (r : ℕ) : f i = r ↔ g i = r := by
    have hn : (g i : ℤ) = f i :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [← hn, Int.natCast_inj]
  have hcounts :
      (∑ r ∈ range e, (univ.filter fun i => f i = (r : ℤ)).card) = Fintype.card ι := by
    simp_rw [hmatch]
    rw [sum_card_fiberwise_eq_card_filter]
    have hfilter : univ.filter (fun i => g i ∈ range e) = univ := by
      apply filter_true_of_mem
      intro i _
      have hf := Int.emod_lt_of_pos (labels i) (by omega : (0 : ℤ) < e)
      unfold g f
      exact mem_range.mpr (by omega)
    simp only [hfilter, card_univ]
  calc
    _ ≤ ∑ r ∈ range e, (b/e+1) * (univ.filter fun i => f i = (r : ℤ)).card := by
      apply sum_le_sum
      intro r _
      let s := (univ.filter fun i => f i = (r : ℤ)).card
      have hs : s ≤ b/e+1 := card_residue_le labels hinj a b e r hl hu
      change balancedPairs s ≤ (b/e+1) * s
      have h := balancedPairs_le s 0
      simp only [add_zero, Nat.choose_zero_succ] at h
      exact h.trans ((Nat.choose_le_pow _ _).trans (by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ hs))
    _ = _ := by rw [← mul_sum, hcounts]

/-- The signed allowance has a uniform reciprocal-order majorant. -/
theorem abs_signedAllowance_unequal_le (n e : ℕ) (he : 0 < e) (hL : e ≤ 174*n) :
    |(signedAllowance (unequalRow n) (unequalCol n) e : ℝ)| ≤ 155000 * (n : ℝ)^2 / e := by
  have hr (i : Fin (unequalSize n)) := unequalRow_bounds n i
  have hc (i : Fin (unequalSize n)) := unequalCol_bounds n i
  have hrow := collisionCount_le (unequalRow n) (unequalRow_strictMono n).injective
    (9*n) (183*n) e he (fun i => (hr i).1) (fun i => by have := (hr i).2; omega)
  have hcol := collisionCount_le (unequalCol n) (unequalCol_strictMono n).injective
    (9*n) (183*n) e he (fun i => by have := (hc i).1; omega) (fun i => by have := (hc i).2; omega)
  rw [Fintype.card_fin] at hrow hcol
  unfold unequalSize at hrow hcol
  have hcast : ((183*n/e : ℕ) : ℝ) ≤ 183 * (n : ℝ) / e := by
    apply (le_div_iff₀ (by exact_mod_cast he)).mpr
    exact_mod_cast Nat.div_mul_le_self (183*n) e
  have hcb : (((183*n/e+1)*(177*n) : ℕ) : ℝ) ≤
      (183 * (n : ℝ)/e+1)*(177*n) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (add_le_add_left hcast _) (by positivity)
  have he0 : 0 < (e : ℝ) := by exact_mod_cast he
  have hL' : (e : ℝ) ≤ 174*n := by exact_mod_cast hL
  have hbound : (160 : ℝ)*n + 2*((183 * (n : ℝ)/e+1)*(177*n)) ≤
      155000*(n : ℝ)^2/e := by
    apply (le_div_iff₀ he0).mpr
    field_simp
    nlinarith only [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hL'), sq_nonneg (n : ℝ)]
  have hhi : 0 ≤ (highIndexCount (unequalRow n) (unequalCol n) e : ℤ) := by positivity
  have hnR : (collisionCount (unequalRow n) e : ℝ) ≤ _ := (by exact_mod_cast hrow :
      (collisionCount (unequalRow n) e : ℝ) ≤ (((183*n/e+1)*(177*n) : ℕ) : ℝ)).trans hcb
  have hnC : (collisionCount (unequalCol n) e : ℝ) ≤ _ := (by exact_mod_cast hcol :
      (collisionCount (unequalCol n) e : ℝ) ≤ (((183*n/e+1)*(177*n) : ℕ) : ℝ)).trans hcb
  unfold signedAllowance
  rw [coreHeight_unequal]
  push_cast
  rw [abs_le]
  constructor
  · apply le_min
    · have he' : 0 ≤ 155000 * (n : ℝ)^2/e := by positivity
      have hh' : 0 ≤ (highIndexCount (unequalRow n) (unequalCol n) e : ℝ) := by positivity
      exact (neg_nonpos.mpr he').trans hh'
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      apply le_min <;> linarith only [hbound, hnR, hnC, hn]
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    have hc0 : (0 : ℝ) ≤ collisionCount (unequalRow n) e := by positivity
    have hterm : 0 ≤ 2*((183 * (n : ℝ)/e+1)*(177*n)) := by positivity
    exact (sub_le_self _ hc0).trans ((le_add_of_nonneg_right hterm).trans hbound)

/-- Bound the total allowance mass by a harmonic sum. This controls the
evaluation error while retaining the signed degree in the main term. -/
theorem sum_abs_signedAllowance_unequal_le (n : ℕ) :
    (∑ i ∈ range (174*n-1), |(signedAllowance (unequalRow n) (unequalCol n) (i+1) : ℝ)|) ≤
      155000 * (n : ℝ)^2 * (harmonic (174*n-1) : ℝ) := by
  calc
    _ ≤ ∑ i ∈ range (174*n-1), (155000 * (n : ℝ)^2 / (i+1)) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      simpa only [Nat.cast_add, Nat.cast_one] using
        abs_signedAllowance_unequal_le n (i+1) (by omega) (by omega)
    _ = _ := by
      rw [harmonic, Rat.cast_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      push_cast
      ring

end LambertGap.RootLocal
