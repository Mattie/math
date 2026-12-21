module

public import RadiusPeriodic
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciMass
open FibonacciSpacing.Numeric

def blockPolynomial (k : ℕ) (x δ : ℝ) :=
  match k with
  | 0 => x
  | 1 => 6*x*(x-δ)
  | _ => 24*x*(x-δ)*(2*x-δ)

theorem blockPolynomial_sum (B k : ℕ) (hk : k ≤ 2) :
    (∑ i ∈ range B, ((12*i:ℕ):ℝ)^k) = blockPolynomial k B 1 := by
  induction B with
  | zero => interval_cases k <;> simp [blockPolynomial]
  | succ B ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    interval_cases k <;> unfold blockPolynomial <;> push_cast <;> ring

theorem blockPolynomial_sum_succ (B k : ℕ) (hk : k ≤ 2) :
    (∑ i ∈ range B, ((12*(i+1):ℕ):ℝ)^k) = blockPolynomial k B (-1) := by
  induction B with
  | zero => interval_cases k <;> simp [blockPolynomial]
  | succ B ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    interval_cases k <;> unfold blockPolynomial <;> push_cast <;> ring

theorem blockPolynomial_scale (k : ℕ) (hk : k ≤ 2) (x u z : ℝ) :
    blockPolynomial k x u / z^(k+1) = blockPolynomial k (x/z) (u/z) := by
  interval_cases k <;> unfold blockPolynomial <;>
    by_cases hz : z=0 <;> simp [hz] <;> field_simp

theorem blockPolynomial_zero (k : ℕ) (hk : k ≤ 2) (x : ℝ) :
    blockPolynomial k x 0 = 12^k*x^(k+1)/(k+1:ℕ) := by
  interval_cases k <;> norm_num [blockPolynomial] <;> ring

theorem blockPolynomial_continuous (k : ℕ) :
    Continuous fun xy : ℝ × ℝ => blockPolynomial k xy.1 xy.2 := by
  cases k with
  | zero => exact continuous_fst
  | succ k =>
    cases k with
    | zero =>
      change Continuous fun xy : ℝ × ℝ => 6*xy.1*(xy.1-xy.2)
      fun_prop
    | succ k =>
      change Continuous fun xy : ℝ × ℝ => 24*xy.1*(xy.1-xy.2)*(2*xy.1-xy.2)
      fun_prop

theorem cap_block_limit (m : Mode) :
    Tendsto (fun n : ℕ => ((cap n m/12:ℕ):ℝ)/(n:ℝ)) atTop
      (𝓝 ((m.slope:ℝ)*(m.cutoff:ℝ)/12)) := by
  let a := (m.slope:ℝ)*(m.cutoff:ℝ)/12
  have ha : 0 ≤ a := by
    unfold a
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (cutoff_range m).1.le) (by norm_num)
  have h := (tendsto_nat_floor_mul_div_atTop (R:=ℝ) ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (⌊a*(n:ℝ)⌋₊:ℝ)/(n:ℝ) = _
  unfold cap a
  rw [show (m.slope:ℝ)*(m.cutoff:ℝ)/12*(n:ℝ) =
    ((m.slope:ℝ)*(m.cutoff:ℝ)*(n:ℝ))/((12:ℕ):ℝ) by push_cast; ring]
  rw [Nat.floor_div_natCast]

theorem prefix_moment_lim (m : Mode) {k : ℕ} (hk : k ≤ 2) :
    Tendsto (fun n : ℕ => prefixMoment m (cap n m) k / (n:ℝ)^(k+1)) atTop
      (𝓝 ((periodWeight m:ℝ)*12^k*((m.slope:ℝ)*(m.cutoff:ℝ)/12)^(k+1)/(k+1:ℕ))) := by
  let B (n : ℕ) := cap n m/12
  let x := (m.slope:ℝ)*(m.cutoff:ℝ)/12
  have hB : Tendsto (fun n : ℕ => (B n:ℝ)/(n:ℝ)) atTop (𝓝 x) := cap_block_limit m
  have hδ := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have hPlus : Tendsto (fun n : ℕ => ((B n:ℝ)+1)/(n:ℝ)) atTop (𝓝 x) := by
    simpa only [add_zero,← add_div] using hB.add hδ
  have hNeg : Tendsto (fun n : ℕ => (-1:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div,neg_zero] using hδ.neg
  have hC := (blockPolynomial_continuous k).tendsto (x,0)
  have hlo := ((hC.comp (hB.prodMk_nhds hδ)).const_mul (periodWeight m:ℝ))
  have hhi := ((hC.comp (hPlus.prodMk_nhds hNeg)).const_mul (periodWeight m:ℝ))
  change Tendsto (fun n : ℕ => (periodWeight m:ℝ)*blockPolynomial k ((B n:ℝ)/(n:ℝ)) (1/(n:ℝ)))
    atTop (𝓝 ((periodWeight m:ℝ)*blockPolynomial k x 0)) at hlo
  change Tendsto (fun n : ℕ => (periodWeight m:ℝ)*blockPolynomial k (((B n:ℝ)+1)/(n:ℝ)) ((-1)/(n:ℝ)))
    atTop (𝓝 ((periodWeight m:ℝ)*blockPolynomial k x 0)) at hhi
  have hx : (periodWeight m:ℝ)*blockPolynomial k x 0 =
      (periodWeight m:ℝ)*12^k*x^(k+1)/(k+1:ℕ) := by rw [blockPolynomial_zero k hk]; ring
  rw [hx] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · apply Eventually.of_forall
    intro n
    rw [← blockPolynomial_scale k hk,← mul_div_assoc]
    have h := (prefix_bounds m (cap n m) k).1
    change (periodWeight m:ℝ)*(∑ b ∈ range (B n), ((12*b:ℕ):ℝ)^k) ≤ _ at h
    rw [blockPolynomial_sum _ _ hk] at h
    exact div_le_div_of_nonneg_right h (by positivity)
  · apply Eventually.of_forall
    intro n
    rw [← blockPolynomial_scale k hk,← mul_div_assoc]
    have h := (prefix_bounds m (cap n m) k).2
    change _ ≤ (periodWeight m:ℝ)*(∑ b ∈ range (B n+1), ((12*(b+1):ℕ):ℝ)^k) at h
    rw [blockPolynomial_sum_succ _ _ hk,Nat.cast_succ] at h
    exact div_le_div_of_nonneg_right h (by positivity)

theorem mode_moment_lim (m : Mode) {k : ℕ} (hk : k ≤ 2) :
    Tendsto (fun n : ℕ => (prefixMoment m (cap n m) k/(m.slope:ℝ)^k)/(n:ℝ)^(k+1))
      atTop (𝓝 ((modeDensity m:ℝ)*(m.cutoff:ℝ)^(k+1)/(k+1:ℕ))) := by
  have h := (prefix_moment_lim m hk).div_const ((m.slope:ℝ)^k)
  have hs : (m.slope:ℝ) ≠ 0 := by exact_mod_cast (slope_range m).1.ne'
  have hc : (m.slope:ℝ)*(periodWeight m:ℝ) = 12*(modeDensity m:ℝ) := by
    exact_mod_cast modeDensity_check m
  have he : ((periodWeight m:ℝ)*12^k*((m.slope:ℝ)*(m.cutoff:ℝ)/12)^(k+1)/(k+1:ℕ)) /
      (m.slope:ℝ)^k = (modeDensity m:ℝ)*(m.cutoff:ℝ)^(k+1)/(k+1:ℕ) := by
    calc
      _ = ((periodWeight m:ℝ)*(m.slope:ℝ)/12)*(m.cutoff:ℝ)^(k+1)/(k+1:ℕ) := by
        interval_cases k <;> norm_num <;> field_simp; ring
      _ = _ := by rw [mul_comm (periodWeight m:ℝ),hc]; ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [div_div,mul_comm ((n:ℝ)^(k+1))]

theorem radial_moment_lim (positive : Bool) {k : ℕ} (hk : k ≤ 2) :
    Tendsto (fun n : ℕ => (∑ i ∈ band n positive, radial i^k)/(n:ℝ)^(k+1)) atTop
      (𝓝 (∑ m : Mode, if m.positive = positive then
        (modeDensity m:ℝ)*(m.cutoff:ℝ)^(k+1)/(k+1:ℕ) else 0)) := by
  have h (m : Mode) :
      Tendsto (fun n : ℕ =>
        (if m.positive = positive then prefixMoment m (cap n m) k/(m.slope:ℝ)^k else 0)/(n:ℝ)^(k+1))
        atTop (𝓝 (if m.positive = positive then (modeDensity m:ℝ)*(m.cutoff:ℝ)^(k+1)/(k+1:ℕ) else 0)) := by
    by_cases hm : m.positive = positive
    · simpa only [hm,ite_true] using mode_moment_lim m hk
    · simpa only [hm,ite_false,zero_div] using (tendsto_const_nhds (x:=(0:ℝ)))
  have hl := tendsto_finsetSum (univ : Finset Mode) (fun m _ => h m)
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  change _ = (∑ i ∈ band n positive, radial i^k)/(n:ℝ)^(k+1)
  rw [sum_radial_pow,sum_div]

end FibFrame.Gates
