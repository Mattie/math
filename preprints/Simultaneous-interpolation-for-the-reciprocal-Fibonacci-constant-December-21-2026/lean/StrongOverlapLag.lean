module

public import LevelOverlapPade

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset

theorem overlap_row_offset_sum {ι : Type*} (S : Finset ι) (r : ι → ℕ)
    (hinj : Set.InjOn r S) :
    (S.card:ℝ)*((S.card:ℝ)-1)/2 ≤ ∑ i ∈ S, (r i:ℝ) := by
  classical
  have hr := sum_monotone_prefix (S.image r) (F:=fun i => (i:ℝ))
    (fun _ _ h => Nat.cast_le.mpr h)
  have hk (m : ℕ) : (∑ i ∈ range m, (i:ℝ)) = (m:ℝ)*((m:ℝ)-1)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  rw [card_image_of_injOn hinj,hk,sum_image hinj] at hr
  exact hr

theorem overlap_column_offset_sum {ι : Type*} (S : Finset ι) (c : ι → ℕ)
    (hMult : ∀ t, (S.filter fun i => c i=t).card ≤ 2) :
    (S.card:ℝ)^2/4-(S.card:ℝ) ≤ ∑ i ∈ S, (c i:ℝ) := by
  have h := ramp_mass_lower S c 0 0 (by norm_num) (fun _ _ => Nat.zero_le _) hMult
  simpa only [sub_zero,ramp_of_nonneg (Nat.cast_nonneg _)] using h

theorem overlap_lag_squares {ι : Type*} (S : Finset ι) (r c : ι → ℕ)
    (hinj : Set.InjOn r S) (hMult : ∀ t, (S.filter fun i => c i=t).card ≤ 2) :
    (9/16:ℝ)*(S.card:ℝ)^3-(9/4:ℝ)*(S.card:ℝ)^2 ≤
      ∑ i ∈ S, ((r i:ℝ)+(c i:ℝ))^2 := by
  let m := (S.card:ℝ)
  let p := 3*m/4
  have hp : 0 ≤ p := by unfold p m; positivity
  have hR := overlap_row_offset_sum S r hinj
  have hC := overlap_column_offset_sum S c hMult
  have hsum : (3/4:ℝ)*m^2-(3/2:ℝ)*m ≤ ∑ i ∈ S, ((r i:ℝ)+(c i:ℝ)) := by
    unfold m
    rw [sum_add_distrib]
    linarith only [hR,hC]
  have hSq := sum_nonneg (s:=S) (fun i _ => sq_nonneg ((r i:ℝ)+(c i:ℝ)-p))
  have heq : (∑ i ∈ S, ((r i:ℝ)+(c i:ℝ)-p)^2) =
      (∑ i ∈ S, ((r i:ℝ)+(c i:ℝ))^2) -
        2*p*(∑ i ∈ S, ((r i:ℝ)+(c i:ℝ)))+m*p^2 := by
    rw [mul_sum,← sum_sub_distrib,← show (∑ _i ∈ S,p^2) = m*p^2 by
      simp [m]]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [heq] at hSq
  have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*p by positivity)
  change (9/16:ℝ)*m^3-(9/4:ℝ)*m^2 ≤ _
  unfold p at hh hSq
  nlinarith only [hh,hSq]

theorem entire_overlap_credit {ι : Type*} (S : Finset ι) (r c : ι → ℕ)
    (hinj : Set.InjOn r S) (hMult : ∀ t, (S.filter fun i => c i=t).card ≤ 2) :
    (S.card:ℝ)^3/1028-(S.card:ℝ)^2 ≤
      (∑ i ∈ S, ((r i:ℝ)+(c i:ℝ)+1)^2)/578 := by
  have hh := overlap_lag_squares S r c hinj hMult
  have hsum := sum_le_sum (s:=S) (fun i _ =>
    pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (r i:ℝ)+(c i:ℝ))
      (show (r i:ℝ)+(c i:ℝ) ≤ (r i:ℝ)+(c i:ℝ)+1 by linarith) 2)
  have hc : 0 ≤ (S.card:ℝ)^3 := by positivity
  have hs : 0 ≤ (S.card:ℝ)^2 := by positivity
  linarith only [hh,hsum,hc,hs]

end FibFrame.Gates
