module

public import StrongOverlapGroup
public import StrongOverlapLayerCake

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset

/- Rows have distinct offsets.  There are two possible columns at each offset.
The mixed moment below uses just these facts, with no hypothesis on their pairing. -/

theorem joint_square_prefix (m : ℕ) :
    (m:ℝ)^3/3-(m:ℝ)^2 ≤ ∑ i ∈ range m, (i:ℝ)^2 := by
  have hs (k : ℕ) : (∑ i ∈ range k, (i:ℝ)^2) =
      (k:ℝ)*((k:ℝ)-1)*(2*(k:ℝ)-1)/6 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  rw [hs]
  nlinarith only [sq_nonneg (m:ℝ),Nat.cast_nonneg (α:=ℝ) m]

theorem joint_squares {ι : Type*} (S : Finset ι) (r : ι → ℕ)
    (hr : Set.InjOn r S) :
    (S.card:ℝ)^3/3-(S.card:ℝ)^2 ≤ ∑ i ∈ S, (r i:ℝ)^2 := by
  have h := sum_monotone_prefix (S.image r) (F:=fun x => (x:ℝ)^2)
    (fun _ _ h => pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 2)
  rw [card_image_of_injOn hr,sum_image hr] at h
  exact (joint_square_prefix _).trans h

theorem joint_mixed {ι : Type*} (S : Finset ι) (r c : ι → ℕ)
    (hr : Set.InjOn r S) (hc : ∀ t, (S.filter fun i => c i=t).card ≤ 2) :
    (S.card:ℝ)^3/3-(S.card:ℝ)^2 ≤ 4*∑ i ∈ S, (r i:ℝ)*((c i:ℝ)+1) := by
  classical
  let m := S.card
  let v (i : ι) := min m (r i)
  have hv (i : ι) (_ : i ∈ S) : v i ≤ m := min_le_left _ _
  have hcol (u : ℕ) (hu : u ∈ range m) :
      ((m-1-u:ℕ):ℝ)^2 ≤ 4 * ∑ i ∈ S.filter (fun i => u < v i), ((c i:ℝ)+1) := by
    let B := S.filter (fun i => v i ≤ u)
    let T := S.filter (fun i => u < v i)
    have hmin : u < m := mem_range.mp hu
    have hB : B.card ≤ u+1 := by
      suffices B.card ≤ (range (u+1)).card by simpa using this
      apply card_le_card_of_injOn r _ (hr.mono (show (B:Set ι) ⊆ S from filter_subset ..))
      intro i hi
      have h := (mem_filter.mp hi).2
      change min m (r i) ≤ u at h
      apply mem_range.mpr
      omega
    have he : T.card+B.card = S.card := by
      simpa only [T,B,not_lt] using card_filter_add_card_filter_not (s:=S) (fun i => u < v i)
    have ht : m-1-u ≤ T.card := by unfold m; omega
    have hmul (t : ℕ) : (T.filter fun i => c i=t).card ≤ 2 := by
      apply le_trans (card_le_card _) (hc t)
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,h⟩
    have hsum := overlap_column_offset_sum T c hmul
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr ht : ((m-1-u:ℕ):ℝ) ≤ T.card) 2
    change _ ≤ 4 * ∑ i ∈ T, ((c i:ℝ)+1)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    linarith only [hs,hsum]
  have hall := sum_le_sum hcol
  rw [← mul_sum,← sum_lifetime S v hv (fun i _ => (c i:ℝ)+1)] at hall
  have hrev : (∑ u ∈ range m, ((m-1-u:ℕ):ℝ)^2) = ∑ u ∈ range m, (u:ℝ)^2 := by
    simpa only [Nat.sub_sub,add_comm] using sum_range_reflect (fun i => (i:ℝ)^2) m
  rw [hrev] at hall
  refine ((joint_square_prefix m).trans hall).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply sum_le_sum
  intro i _
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by positivity)

theorem joint_high_charge {ι : Type*} (T : Finset ι) (r c a : ι → ℕ)
    (hr : Set.InjOn r T) (hc : ∀ t, (T.filter fun i => c i=t).card ≤ 2)
    (ha : Set.InjOn a T) (hcap : ∀ i ∈ T, a i ≤ 2*(c i+1)) :
    (T.card:ℝ)^3/(41.04:ℝ)^2-(T.card:ℝ)^2 ≤
      ∑ i ∈ T, (((r i:ℝ)+(c i:ℝ)+1)^2/578 - (r i:ℝ)^2/802.5) := by
  have h₁ := joint_squares T r hr
  have h₂ := joint_mixed T r c hr hc
  have h₃ := joint_squares T a ha
  have hc₂ : (∑ i ∈ T, (a i:ℝ)^2) ≤ 4*∑ i ∈ T, ((c i:ℝ)+1)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h : (a i:ℝ) ≤ 2*((c i:ℝ)+1) := by exact_mod_cast hcap i hi
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans (by ring_nf; exact le_rfl)
  have he : (∑ i ∈ T, (((r i:ℝ)+(c i:ℝ)+1)^2/578 - (r i:ℝ)^2/802.5)) =
      (1/578-1/802.5)* (∑ i ∈ T, (r i:ℝ)^2) +
        2/578 * (∑ i ∈ T, (r i:ℝ)*((c i:ℝ)+1)) +
        1/578 * ∑ i ∈ T, ((c i:ℝ)+1)^2 := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he]
  norm_num
  linarith only [h₁,h₂,h₃,hc₂,pow_nonneg (Nat.cast_nonneg (α:=ℝ) T.card) 3,
    sq_nonneg (T.card:ℝ)]

theorem joint_cubics {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3/1850 ≤ (x+y)^3/(3*802.5)+x^3/2334+y^3/(41.04:ℝ)^2 := by
  let t := (x+y)/89.36
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 := mul_nonneg (sq_nonneg (x/48.32-t)) (show 0 ≤ x/48.32+2*t by positivity)
  have h2 := mul_nonneg (sq_nonneg (y/41.04-t)) (show 0 ≤ y/41.04+2*t by positivity)
  have h3 := pow_nonneg hx 3
  have h4 := pow_nonneg (add_nonneg hx hy) 3
  unfold t at h1 h2
  norm_num at h1 h2 ⊢
  linarith only [h1,h2,h3,h4]

end FibFrame.Gates
