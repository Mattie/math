module

public import LambertGap.CollisionProfiles
public import LambertGap.UnequalCutoff

@[expose] public section

/-! The exact sampled profile of the unequal signed cyclotomic allowance. -/
namespace LambertGap.UnequalCutoff

open RootLocal Cutoff
open Finset

noncomputable section

def unequalRowCollision (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..t, (collisionCost
    (intervalCount 0 (9/160) t z + intervalCount (9/160+3/160) (9/160+3/160+1+8/160) t z) : ℝ)

def unequalColCollision (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..t, (collisionCost
    (intervalCount 0 (8/160) t z + intervalCount (8/160+5/160) (8/160+5/160+1+9/160) t z) : ℝ)

def unequalHighProfile (t : ℝ) : ℝ :=
  min (1+8/160) (max (3/160+1+8/160-t) 0) +
    min (1+9/160) (max (5/160+1+9/160-t) 0)

/-- The signed pole profile on the normalized root-order axis. -/
def unequalPoleProfile (t : ℝ) : ℝ :=
  min (unequalHighProfile t) (min (1 - unequalRowCollision t) (1 - unequalColCollision t))

theorem signedIntegral_eq_unequalPoleProfile :
    signedIntegral = ∫ t in (0 : ℝ)..(5/160+1+9/160), t * unequalPoleProfile t := rfl

private theorem rowCollision_eq_sample (n e : ℕ) (hn : 0 < n) (he : 0 < e) :
    unequalRowCollision ((e : ℝ)/(160*n)) = (collisionCount (unequalRow n) e : ℝ)/(160*n) := by
  let labels := fun i => unequalRow n i + (9*(n : ℤ))
  have hinj : Function.Injective labels :=
    fun _ _ h => (unequalRow_strictMono n).injective (add_right_cancel h)
  have hrange : Set.range labels = Set.Ico 0 (9*(n : ℤ)) ∪ Set.Ico (12*n : ℤ) (180*n) := by
    change Set.range ((fun s : ℤ => s+9*(n : ℤ)) ∘ unequalRow n) = _
    rw [Set.range_comp, range_unequalRow, Set.image_union,
      Set.image_add_const_Ico, Set.image_add_const_Ico]
    simp only [neg_add_cancel, zero_add]
    congr 2 <;> ring
  have h := collisionIntegral_eq_collisionCount labels hinj 0 (9*n) (12*n) (180*n)
    (by omega) (by omega) (by omega) hrange (by positivity : 0 < (160*(n : ℝ))) e he
  have hs : collisionCount labels e = collisionCount (unequalRow n) e :=
    collisionCount_translate _ _ _ he
  rw [hs] at h
  unfold unequalRowCollision
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h9 : 9*(n : ℝ)/(160*n) = 9/160 := by field_simp
  have h12 : 12*(n : ℝ)/(160*n) = 9/160+3/160 := by field_simp; norm_num
  have h180 : 180*(n : ℝ)/(160*n) = 9/160+3/160+1+8/160 := by field_simp; norm_num
  push_cast at h
  rw [zero_div, h9, h12, h180] at h
  exact h

private theorem colCollision_eq_sample (n e : ℕ) (hn : 0 < n) (he : 0 < e) :
    unequalColCollision ((e : ℝ)/(160*n)) = (collisionCount (unequalCol n) e : ℝ)/(160*n) := by
  let labels := fun i => unequalCol n i + (8*(n : ℤ))
  have hinj : Function.Injective labels :=
    fun _ _ h => (unequalCol_strictMono n).injective (add_right_cancel h)
  have hrange : Set.range labels = Set.Ico 0 (8*(n : ℤ)) ∪ Set.Ico (13*n : ℤ) (182*n) := by
    change Set.range ((fun s : ℤ => s+8*(n : ℤ)) ∘ unequalCol n) = _
    rw [Set.range_comp, range_unequalCol, Set.image_union,
      Set.image_add_const_Ico, Set.image_add_const_Ico]
    simp only [neg_add_cancel, zero_add]
    congr 2 <;> ring
  have h := collisionIntegral_eq_collisionCount labels hinj 0 (8*n) (13*n) (182*n)
    (by omega) (by omega) (by omega) hrange (by positivity : 0 < (160*(n : ℝ))) e he
  have hs : collisionCount labels e = collisionCount (unequalCol n) e :=
    collisionCount_translate _ _ _ he
  rw [hs] at h
  unfold unequalColCollision
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h8 : 8*(n : ℝ)/(160*n) = 8/160 := by field_simp
  have h13 : 13*(n : ℝ)/(160*n) = 8/160+5/160 := by field_simp; norm_num
  have h182 : 182*(n : ℝ)/(160*n) = 8/160+5/160+1+9/160 := by field_simp; norm_num
  push_cast at h
  rw [zero_div, h8, h13, h182] at h
  exact h

private theorem high_count_eq_width {ι : Type*} [Fintype ι] [DecidableEq ι]
    (labels : ι → ℤ) (hinj : Function.Injective labels)
    {a b c d e : ℤ} (hb : b ≤ e) (hcd : c ≤ d)
    (hlabels : Set.range labels = Set.Ico a b ∪ Set.Ico c d) :
    ((univ.filter fun i => e ≤ labels i).card : ℝ) =
      min ((d : ℝ)-c) (max ((d : ℝ)-e) 0) := by
  have himage : (univ.filter fun i => e ≤ labels i).map ⟨labels, hinj⟩ = Ico (max c e) d := by
    ext z
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_Ico, max_le_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hz : labels i ∈ Set.range labels := Set.mem_range_self i
      rw [hlabels] at hz
      rcases hz with hl | ⟨hc, hd⟩
      · exact ((hl.2.trans_le hb).not_ge hi).elim
      · exact ⟨⟨hc, hi⟩, hd⟩
    · rintro ⟨⟨hc, he⟩, hd⟩
      have hz : z ∈ Set.range labels := by rw [hlabels]; exact Or.inr ⟨hc, hd⟩
      obtain ⟨i, rfl⟩ := hz
      exact ⟨i, he, rfl⟩
  have hsize := congrArg card himage
  rw [card_map, Int.card_Ico] at hsize
  rw [hsize]
  by_cases hc : e ≤ c
  · have hdc : 0 ≤ (d : ℝ)-c := by exact_mod_cast (show 0 ≤ d-c by omega)
    rw [max_eq_left hc]
    have hqe : (d : ℝ)-c ≤ (d : ℝ)-e := by exact_mod_cast (show d-c ≤ d-e by omega)
    rw [max_eq_left (hdc.trans hqe), min_eq_left hqe]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hcd)
  · rw [max_eq_right (le_of_not_ge hc)]
    have hqe : (d : ℝ)-e ≤ (d : ℝ)-c := by exact_mod_cast (show d-e ≤ d-c by omega)
    by_cases hde : e ≤ d
    · rw [max_eq_left (by exact_mod_cast (show 0 ≤ d-e by omega)), min_eq_right hqe]
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hde)
    · rw [max_eq_right (by exact_mod_cast (show d-e ≤ 0 by omega)),
        min_eq_right (by exact_mod_cast (show 0 ≤ d-c by omega)), Int.toNat_eq_zero.mpr (by omega)]
      norm_num

private theorem highProfile_eq_sample (n e : ℕ) (hn : 0 < n) (he : 0 < e) :
    unequalHighProfile ((e : ℝ)/(160*n)) = (highIndexCount (unequalRow n) (unequalCol n) e : ℝ)/(160*n) := by
  have hr := high_count_eq_width (unequalRow n) (unequalRow_strictMono n).injective
    (e := (e : ℤ)) (by omega) (by omega) (range_unequalRow n)
  have hc := high_count_eq_width (unequalCol n) (unequalCol_strictMono n).injective
    (e := (e : ℤ)) (by omega) (by omega) (range_unequalCol n)
  unfold highIndexCount unequalHighProfile
  rw [Nat.cast_add, hr, hc, add_div]
  have hH : 0 ≤ (160*(n : ℝ)) := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  simp only [← min_div_div_right hH, ← max_div_div_right hH, zero_div]
  have hrw : (171*(n : ℝ)-3*n)/(160*n) = 1+8/160 := by field_simp; ring
  have hcw : (174*(n : ℝ)-5*n)/(160*n) = 1+9/160 := by field_simp; ring
  have hrE : (171*(n : ℝ)-e)/(160*n) = 3/160+1+8/160-e/(160*n) := by
    rw [sub_div]
    congr 1
    field_simp
    norm_num
  have hcE : (174*(n : ℝ)-e)/(160*n) = 5/160+1+9/160-e/(160*n) := by
    rw [sub_div]
    congr 1
    field_simp
    norm_num
  rw [hrw, hcw, hrE, hcE]

/-- Sample the signed minimum at a primitive root order. The collision
integrals and high-index length use the same samples as the discrete clearer. -/
theorem unequalPoleProfile_eq_sample (n e : ℕ) (hn : 0 < n) (he : 0 < e) :
    unequalPoleProfile ((e : ℝ)/(160*n)) =
      (signedAllowance (unequalRow n) (unequalCol n) e : ℝ)/(160*n) := by
  unfold unequalPoleProfile signedAllowance
  rw [rowCollision_eq_sample n e hn he, colCollision_eq_sample n e hn he,
    highProfile_eq_sample n e hn he, coreHeight_unequal]
  push_cast
  have hH : 0 ≤ (160*(n : ℝ)) := by positivity
  simp only [← min_div_div_right hH, sub_div, div_self (show (160*(n : ℝ)) ≠ 0 by positivity)]

end

end LambertGap.UnequalCutoff
