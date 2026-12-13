module

public import LambertGap.ResidueIntegral
public import LambertGap.LocalShapes

@[expose] public section

/-! The discrete collision savings agree with the scaled interval profiles. -/
namespace LambertGap.RootLocal

open Finset
open scoped BigOperators

private theorem twice_choose_two (k : ℕ) : 2 * (k.choose 2 : ℤ) = k * ((k : ℤ)-1) := by
  cases k with
  | zero => norm_num
  | succ k =>
    have hn : (k+1).choose 2 * 2 = (k+1)*k := by
      simpa using (Nat.choose_succ_right_eq (n := k+1) (k := 1))
    have hz : (((k+1).choose 2 : ℕ) : ℤ)*2 = (k+1 : ℤ)*k := by exact_mod_cast hn
    push_cast
    linarith only [hz]

theorem intCast_balancedPairs_eq_collisionCost (k : ℕ) :
    (balancedPairs k : ℤ) = Cutoff.collisionCost k := by
  let d := k/2
  let u := (k+1)/2
  have he : (d : ℤ) = (k : ℤ)/2 := by
    unfold d
    exact Int.natCast_ediv _ _
  unfold balancedPairs Cutoff.collisionCost
  change ((d.choose 2 + u.choose 2 : ℕ) : ℤ) =
    (k : ℤ)/2 * ((k : ℤ) - (k : ℤ)/2 - 1)
  rw [← he, Nat.cast_add]
  have hsum : (k : ℤ) = (d : ℤ) + u := by dsimp [d, u]; omega
  rcases (show u = d ∨ u = d+1 by dsimp [u,d]; omega) with h | h
  · have hu : (u : ℤ) = d := by exact_mod_cast h
    nlinarith only [twice_choose_two d, twice_choose_two u, hsum, hu,
      congrArg (fun v : ℤ => v * (d : ℤ)) hsum,
      congrArg (fun v : ℤ => v * (d : ℤ)) hu,
      congrArg (fun v : ℤ => v * (u : ℤ)) hu]
  · rw [h] at hsum ⊢
    push_cast at hsum ⊢
    rw [hsum]
    have hz := twice_choose_two (d+1)
    push_cast at hz
    nlinarith only [twice_choose_two d, hz]

/-- The continuous quadratic lower bound for the collision cost. -/
theorem quadratic_le_collisionCost (k : ℤ) :
    (k : ℝ)^2/4 - (k : ℝ)/2 ≤ (Cutoff.collisionCost k : ℝ) := by
  let d := k/2
  have h : k = 2*d ∨ k = 2*d+1 := by dsimp [d]; omega
  change (k : ℝ)^2/4 - (k : ℝ)/2 ≤ ((d*(k-d-1) : ℤ) : ℝ)
  push_cast
  rcases h with h | h
  · have he : (k : ℝ) = 2*d := by exact_mod_cast h
    rw [he]
    ring_nf
    rfl
  · have he : (k : ℝ) = 2*d+1 := by exact_mod_cast h
    rw [he]
    ring_nf
    norm_num

private theorem sum_residue_class_cards {ι : Type*} [Fintype ι] [DecidableEq ι]
    (labels : ι → ℤ) (e : ℕ) (he : 0 < e) :
    ∑ r ∈ range e, (univ.filter fun i => labels i % (e : ℤ) = (r : ℤ)).card =
      Fintype.card ι := by
  let f := fun i => (labels i % (e : ℤ)).toNat
  have heq (i : ι) (r : ℕ) : labels i % (e : ℤ) = r ↔ f i = r := by
    have hn : (f i : ℤ) = labels i % (e : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    rw [← hn, Int.natCast_inj]
  simp_rw [heq]
  rw [sum_card_fiberwise_eq_card_filter]
  have hfilter : univ.filter (fun i => f i ∈ range e) = univ := by
    apply filter_true_of_mem
    intro i _
    have hf := Int.emod_lt_of_pos (labels i) (by omega : (0 : ℤ) < e)
    unfold f
    exact mem_range.mpr (by omega)
  simp only [hfilter, card_univ]

/-- A lower bound depending only on the total number of labels. The inequality
comes from the tangent to the quadratic collision cost at the mean fiber size. -/
theorem collisionCount_ge_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (labels : ι → ℤ) (e : ℕ) (he : 0 < e) :
    (Fintype.card ι : ℝ)^2/(4*e) - (Fintype.card ι : ℝ)/2 ≤ (collisionCount labels e : ℝ) := by
  let T : ℝ := Fintype.card ι
  let m := fun r : ℕ => (univ.filter fun i => labels i % (e : ℤ) = (r : ℤ)).card
  let avg := T/(e : ℝ)
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hsum : (∑ r ∈ range e, (m r : ℝ)) = T := by
    unfold m T
    exact_mod_cast sum_residue_class_cards labels e he
  have ht (r : ℕ) :
      (avg/2-1/2)*(m r : ℝ) - avg^2/4 ≤ (balancedPairs (m r) : ℝ) := by
    have h := quadratic_le_collisionCost (m r : ℤ)
    rw [← intCast_balancedPairs_eq_collisionCost, Int.cast_natCast, Int.cast_natCast] at h
    nlinarith only [h, sq_nonneg ((m r : ℝ)-avg)]
  unfold collisionCount
  push_cast
  calc
    _ = ∑ r ∈ range e, ((avg/2-1/2)*(m r : ℝ)-avg^2/4) := by
      rw [sum_sub_distrib, ← mul_sum, hsum, sum_const, card_range, nsmul_eq_mul]
      unfold avg T
      field_simp
      ring
    _ ≤ _ := sum_le_sum fun r _ => ht r

/-- The negative reciprocal-order term controls the small-root-order panel. -/
theorem signedAllowance_unequal_le_head (n e : ℕ) (he : 0 < e) :
    (signedAllowance (unequalRow n) (unequalCol n) e : ℝ) ≤
      (160*n : ℝ) + (177*n : ℝ)/2 - (177*n : ℝ)^2/(4*e) := by
  have h := collisionCount_ge_average (unequalRow n) e he
  rw [Fintype.card_fin] at h
  change ((177*n : ℕ) : ℝ)^2/(4*e) - ((177*n : ℕ) : ℝ)/2 ≤ _ at h
  push_cast at h
  have hle : signedAllowance (unequalRow n) (unequalCol n) e ≤
      (160*n : ℕ) - (collisionCount (unequalRow n) e : ℤ) := by
    unfold signedAllowance
    rw [coreHeight_unequal]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hr : (signedAllowance (unequalRow n) (unequalCol n) e : ℝ) ≤
      160*n - (collisionCount (unequalRow n) e : ℝ) := by exact_mod_cast hle
  linarith only [h, hr]

private theorem residue_translate_iff (x y shift e : ℤ) :
    (x+shift) % e = (y+shift) % e ↔ x % e = y % e := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [show x + shift - (y + shift) = x-y by ring]

theorem collisionCount_translate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (indices : ι → ℤ) (shift : ℤ) (e : ℕ) (he : 0 < e) :
    collisionCount (fun i => indices i+shift) e = collisionCount indices e := by
  have he0 : (0 : ℤ) < e := by exact_mod_cast he
  symm
  unfold collisionCount
  let perm := fun r : ℕ => (((r : ℤ)+shift) % (e : ℤ)).toNat
  have hp (r : ℕ) : (perm r : ℤ) = ((r : ℤ)+shift) % (e : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ he0.ne')
  apply sum_bij (fun r _ => perm r)
  · intro r _
    have hh := Int.emod_lt_of_pos ((r : ℤ)+shift) he0
    have hp' := hp r
    exact mem_range.mpr (by omega)
  · intro r hr s hs h
    have heq := congrArg (fun n : ℕ => (n : ℤ)) h
    rw [hp, hp, residue_translate_iff] at heq
    rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ r)
        (by exact_mod_cast mem_range.mp hr),
      Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ s)
        (by exact_mod_cast mem_range.mp hs)] at heq
    exact_mod_cast heq
  · intro r hr
    let s := (((r : ℤ)-shift) % (e : ℤ)).toNat
    have hs : (s : ℤ) = ((r : ℤ)-shift) % (e : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ he0.ne')
    have hlt := Int.emod_lt_of_pos ((r : ℤ)-shift) he0
    refine ⟨s, mem_range.mpr (by omega), ?_⟩
    have haux : ((s : ℤ)+shift) % (e : ℤ) = (((r : ℤ)-shift)+shift) % (e : ℤ) :=
      (residue_translate_iff _ _ _ _).mpr (by rw [hs, Int.emod_emod])
    have heq : (perm s : ℤ) = (r : ℤ) := by
      rw [hp, haux, sub_add_cancel, Int.emod_eq_of_lt (by omega) (by exact_mod_cast mem_range.mp hr)]
    exact_mod_cast heq
  · intro r hr
    apply congrArg balancedPairs
    apply congrArg Finset.card
    ext i
    simp only [mem_filter, mem_univ, true_and, hp, residue_translate_iff]
    rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ r) (by exact_mod_cast mem_range.mp hr)]

private theorem card_fiber_eq_two_intervals {ι : Type*} [Fintype ι] [DecidableEq ι]
    (indices : ι → ℤ) (hinj : Function.Injective indices) (a b c d : ℤ)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hlabels : Set.range indices = Set.Ico a b ∪ Set.Ico c d)
    (r e : ℕ) (he : 0 < e) (hr : r < e) :
    ((univ.filter fun i => indices i % (e : ℤ) = (r : ℤ)).card : ℤ) =
      Cutoff.intervalCount a b e r + Cutoff.intervalCount c d e r := by
  let f : ι ↪ ℤ := ⟨indices, hinj⟩
  have hmap : (univ.filter fun i => indices i % (e : ℤ) = (r : ℤ)).map f =
      ((Ico a b ∪ Ico c d).filter fun i => i % (e : ℤ) = (r : ℤ)) := by
    ext z
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_union, mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hz : indices i ∈ Set.range indices := Set.mem_range_self i
      rw [hlabels] at hz
      exact ⟨hz, hi⟩
    · intro ⟨hz, hrz⟩
      have hh : z ∈ Set.range indices := by rw [hlabels]; exact hz
      obtain ⟨i, rfl⟩ := hh
      exact ⟨i, hrz, rfl⟩
  have hdis : Disjoint (Ico a b) (Ico c d) := by
    apply disjoint_left.mpr
    intro i hi₁ hi₂
    exact ((mem_Ico.mp hi₁).2.not_ge ((hbc).trans (mem_Ico.mp hi₂).1))
  have hsize := congrArg card hmap
  simp only [card_map, filter_union, card_union_of_disjoint
    (hdis.mono (filter_subset _ _) (filter_subset _ _))] at hsize
  rw [hsize, Nat.cast_add,
    ← Cutoff.intervalCount_eq_card_residue a b e r hab (by exact_mod_cast he)
      (by omega) (by exact_mod_cast hr),
    ← Cutoff.intervalCount_eq_card_residue c d e r hcd (by exact_mod_cast he)
      (by omega) (by exact_mod_cast hr)]
  simp only [Int.cast_natCast]

/-- The two-interval collision integral is exactly the discrete saving divided
by the scale, at each positive sampled root order. -/
theorem collisionIntegral_eq_collisionCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (indices : ι → ℤ) (hinj : Function.Injective indices) (a b c d : ℤ)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hlabels : Set.range indices = Set.Ico a b ∪ Set.Ico c d)
    {H : ℝ} (hH : 0 < H) (e : ℕ) (he : 0 < e) :
    (∫ z in (0 : ℝ)..(e : ℝ)/H, (Cutoff.collisionCost
      (Cutoff.intervalCount ((a : ℝ)/H) ((b : ℝ)/H) ((e : ℝ)/H) z +
       Cutoff.intervalCount ((c : ℝ)/H) ((d : ℝ)/H) ((e : ℝ)/H) z) : ℝ)) =
      (collisionCount indices e : ℝ) / H := by
  rw [Cutoff.integral_scaled_two_intervals hH a b c d he, collisionCount, Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [← card_fiber_eq_two_intervals indices hinj a b c d hab hbc hcd hlabels r e he (mem_range.mp hr),
    ← intCast_balancedPairs_eq_collisionCost, Int.cast_natCast]

end LambertGap.RootLocal
