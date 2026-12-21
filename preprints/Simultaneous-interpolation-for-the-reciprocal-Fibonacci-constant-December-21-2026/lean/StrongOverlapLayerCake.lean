module

public import StrongOverlapCount

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset

theorem square_is_sum_odds (m : ℕ) :
    (∑ k ∈ range m, (2*(k:ℝ)+1)) = (m:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem squares_layer_cake {ι : Type*} (S : Finset ι) (d : ι → ℕ) (K : ℕ)
    (hK : ∀ i ∈ S, d i ≤ K) :
    (∑ i ∈ S, (d i:ℝ)^2) =
      ∑ u ∈ range K, (2*(u:ℝ)+1)*((S.filter fun i => u < d i).card:ℝ) := by
  simp_rw [← square_is_sum_odds]
  rw [sum_lifetime S d hK]
  apply sum_congr rfl
  intro u _
  simp only [sum_const,nsmul_eq_mul,mul_comm]

theorem ideal_deep_hole_count (q u : ℕ) :
    ((range q).filter fun i => u < i).card = q-(u+1) := by
  rw [show (range q).filter (fun i => u < i) = Ico (u+1) q by
    ext i
    simp [and_comm]]
  rw [Nat.card_Ico]

theorem layer_cake_hole_debit {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    (K q : ℕ) (hK : ∀ i ∈ S, d i ≤ K) (hq : q ≤ K)
    (hD : ∀ u < K, q-u ≤ (S.filter fun i => u ≤ d i).card) :
    (q:ℝ)^3/3-(q:ℝ)^2 ≤ ∑ i ∈ S, (d i:ℝ)^2 := by
  have hSq (m : ℕ) : (∑ i ∈ range m, (i:ℝ)^2) =
      (m:ℝ)*((m:ℝ)-1)*(2*(m:ℝ)-1)/6 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  have h := squares_layer_cake (range q) id K
    (fun i hi => (mem_range.mp hi).le.trans hq)
  have hbig := squares_layer_cake S d K hK
  have hc : (∑ i ∈ range q, (i:ℝ)^2) ≤ ∑ i ∈ S, (d i:ℝ)^2 := by
    rw [show (∑ i ∈ range q, (i:ℝ)^2) = _ from h,hbig]
    apply sum_le_sum
    intro u hu
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change (((range q).filter fun i => u < i).card:ℝ) ≤ _
    rw [ideal_deep_hole_count]
    by_cases hp : u+1 < K
    · exact_mod_cast (show q-(u+1) ≤ (S.filter fun i => u < d i).card by
        simpa only [Nat.succ_le_iff] using hD (u+1) hp)
    · have he : q ≤ u+1 := hq.trans (le_of_not_gt hp)
      simp [Nat.sub_eq_zero_of_le he]
  rw [hSq] at hc
  nlinarith only [hc,sq_nonneg (q:ℝ),Nat.cast_nonneg (α:=ℝ) q]

abbrev HoleSlot := ℕ ⊕ ℕ

def overlapHoleSlots {n : ℕ} (z : Pick n) : Finset HoleSlot :=
  (unusedDepths z false).disjSum (unusedDepths z true)

def overlapHoleGap (n : ℕ) (i : HoleSlot) := hiStart n-1-(Sum.elim id id i)

theorem overlapHoleSlots_gap {n : ℕ} (z : Pick n) (i : HoleSlot)
    (_hi : i ∈ overlapHoleSlots z) : overlapHoleGap n i ≤ hiStart n := by
  unfold overlapHoleGap
  omega

theorem overlapHoleSlots_near_count {n : ℕ} (z : Pick n) :
    (overlapHoleSlots z).card ≤ highCount n (negExponent z)+2 := by
  have hL := usedLowSide_compl z false
  have hR := usedLowSide_compl z true
  have hU := usedLowSides_card z
  have h := hiStart_double n
  unfold overlapHoleSlots
  rw [card_disjSum]
  omega

theorem overlapHoleWeight_compare {n t : ℕ} (ht : t < hiStart n) :
    ((hiStart n-1-t:ℕ):ℝ)^2/negK ≤ overlapHoleWeight n t := by
  have hb := Nat.ceil_lt_add_one (bLevel_nonneg n 0)
  change (hiStart n:ℝ) < bLevel n 0+1 at hb
  have hp : ((hiStart n-1-t:ℕ):ℝ) ≤ bLevel n 0-(t:ℝ) := by
    rw [Nat.cast_sub (show t ≤ hiStart n-1 by omega),
      Nat.cast_sub (show 1 ≤ hiStart n by omega),Nat.cast_one]
    linarith
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2) ?_
  norm_num [negK]

theorem overlapHoleSlots_weight {n : ℕ} (z : Pick n) :
    (∑ i ∈ overlapHoleSlots z, (overlapHoleGap n i:ℝ)^2)/negK ≤
       (∑ t ∈ unusedDepths z false, overlapHoleWeight n t)+
       ∑ t ∈ unusedDepths z true, overlapHoleWeight n t := by
  rw [sum_div]
  unfold overlapHoleSlots overlapHoleGap
  rw [sum_disjSum]
  simp only [Sum.elim_inl,Sum.elim_inr,id_eq]
  exact add_le_add
    (sum_le_sum fun _ hi => overlapHoleWeight_compare (mem_unusedDepths.mp hi).1)
    (sum_le_sum fun _ hi => overlapHoleWeight_compare (mem_unusedDepths.mp hi).1)

end FibFrame.Gates
