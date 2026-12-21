module

public import RadiusMoments
public import RadiusCount
public import PrimaryAverage
public import SampleGeometry
public import FlagRank

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology FibonacciMass FibonacciPrimary
open FibonacciSpacing.Numeric
set_option maxRecDepth 8000

theorem moment_coefficient (positive : Bool) {k : ℕ} (hk : k ≤ 2) :
    (∑ m : Mode, if m.positive = positive then
      (modeDensity m:ℝ)*(m.cutoff:ℝ)^(k+1)/(k+1:ℕ) else 0) =
      (((if positive then FibonacciSpacing.Numeric.pos (k+1) else FibonacciSpacing.Numeric.neg (k+1))/(k+1:ℕ):ℚ):ℝ) := by
  have he : (∑ m : Mode, if m.positive = positive then
    (modeDensity m:ℚ)*m.cutoff^(k+1)/(k+1:ℕ) else 0) =
      (if positive then FibonacciSpacing.Numeric.pos (k+1) else FibonacciSpacing.Numeric.neg (k+1))/(k+1:ℕ) := by
    cases positive <;> interval_cases k <;> decide +kernel
  have hh := congrArg (fun x : ℚ => (x:ℝ)) he
  rw [Rat.cast_sum] at hh
  convert hh using 1
  exact sum_congr rfl fun m _ => by split <;> push_cast <;> rfl

theorem band_card_lim (positive : Bool) :
    Tendsto (fun n : ℕ => ((band n positive).card:ℝ)/(n:ℝ)) atTop
      (𝓝 (if positive then (D:ℝ) else (d:ℝ))) := by
  have h := radial_moment_lim positive (k:=0) (by decide)
  rw [moment_coefficient positive (by decide : 0 ≤ 2)] at h
  cases positive <;> simpa [D,d] using h

theorem band_linear_lim (positive : Bool) :
    Tendsto (fun n : ℕ => (∑ i ∈ band n positive, radial i)/(n:ℝ)^2) atTop
      (𝓝 (if positive then (Wp:ℝ) else (Wn:ℝ))) := by
  have h := radial_moment_lim positive (k:=1) (by decide)
  rw [moment_coefficient positive (by decide : 1 ≤ 2)] at h
  cases positive <;> simpa [Wp,Wn] using h

theorem band_square_lim (positive : Bool) :
    Tendsto (fun n : ℕ => (∑ i ∈ band n positive, radial i^2)/(n:ℝ)^3) atTop
      (𝓝 (if positive then ((FibonacciSpacing.Numeric.pos 3:ℚ):ℝ)/3 else ((FibonacciSpacing.Numeric.neg 3:ℚ):ℝ)/3)) := by
  have h := radial_moment_lim positive (k:=2) (by decide)
  rw [moment_coefficient positive (by decide : 2 ≤ 2)] at h
  cases positive <;> simpa using h

theorem grid_linear_lim :
    Tendsto (fun n : ℕ => (∑ i : Fin (gridCount n), ((2*(gridStart n+(i:ℕ)):ℕ):ℝ))/(n:ℝ)^2)
      atTop (𝓝 (S:ℝ)) := by
  have hQ : Quadratic FibonacciMass.sample := by
    refine ⟨(f:ℝ),(g:ℝ)-(f:ℝ),0,fun t => ?_⟩
    unfold FibonacciMass.sample
    ring
  have h := gridMean_quadratic hQ
  have he : gap/2*((FibonacciMass.sample 0+4*FibonacciMass.sample (1/2)+FibonacciMass.sample 1)/6) =
      (S:ℝ) := by
    unfold gap FibonacciMass.sample
    push_cast [S,M,g,f]
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold gridMean
  simp_rw [FibonacciSample.sample_grid hn,← sum_div]
  rw [div_div,← pow_two,Fin.sum_univ_eq_sum_range (fun i : ℕ => ((2*(gridStart n+i):ℕ):ℝ))]
  simp only [Nat.cast_mul,Nat.cast_ofNat]

theorem jetLength_lim :
    Tendsto (fun n : ℕ => (jetLength n:ℝ)/(n:ℝ)) atTop (𝓝 (j:ℝ)) :=
  (tendsto_nat_floor_mul_div_atTop (R:=ℝ) (by norm_num [j] : (0:ℝ) ≤ (j:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem card_rootIndex (n : ℕ) :
    Fintype.card (RootIndex n) = ∑ b ∈ cells n, degree b.1 b.2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,natDegree_poly]
  exact sum_attach (cells n) (fun b => degree b.1 b.2)

theorem card_bands (n : ℕ) : (band n false).card+(band n true).card = Fintype.card (RootIndex n) := by
  unfold band
  have h := card_filter_add_card_filter_not (s:=(univ : Finset (RootIndex n)))
    (fun i => i.1.val.1.positive = false)
  simpa only [card_univ,Bool.not_eq_false] using h

theorem equation_count_lim :
    Tendsto (fun n : ℕ => (equations n (jetLength n):ℝ)/(n:ℝ)) atTop (𝓝 (R:ℝ)) := by
  have h0 := (jetLength_lim.const_mul 2).add ((band_card_lim false).add (band_card_lim true))
  have h1 := h0.add gridCount_lim
  have he : 2*(j:ℝ)+((d:ℝ)+(D:ℝ))+gap/2=(R:ℝ) := by
    unfold gap
    push_cast [R,M,g,f]
    ring
  simp only [Bool.false_eq_true,ite_false,ite_true] at h1
  rw [he] at h1
  refine h1.congr' (Eventually.of_forall fun n => ?_)
  change _ = (equations n (jetLength n):ℝ)/(n:ℝ)
  rw [eqns_total,← card_rootIndex,← card_bands]
  push_cast
  ring

private theorem floor_half_bounds (x : ℕ) :
    (x:ℝ)-1 ≤ 2*((x/2:ℕ):ℝ) ∧ 2*((x/2:ℕ):ℝ) ≤ (x:ℝ) := by
  constructor
  · have h : (x:ℤ)-1 ≤ 2*((x/2:ℕ):ℤ) := by omega
    have he := (Int.cast_le (R:=ℝ)).mpr h
    simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_one,Int.cast_mul,Int.cast_ofNat] using he
  · exact_mod_cast (show 2*(x/2) ≤ x by omega)

theorem inputDegree_lim :
    Tendsto (fun n : ℕ => (inputDegree n (jetLength n):ℝ)/(n:ℝ)) atTop (𝓝 ((R:ℝ)/2)) := by
  let A (n : ℕ) := equations n (jetLength n)+2*289+lost
  have hA : Tendsto (fun n : ℕ => (A n:ℝ)/(n:ℝ)) atTop (𝓝 (R:ℝ)) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul ((2*289+lost:ℕ):ℝ)
    simp only [mul_zero] at h
    have hh := equation_count_lim.add h
    simp only [add_zero] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    unfold A
    push_cast
    ring
  have hlo : Tendsto (fun n : ℕ => ((A n:ℝ)/(n:ℝ)-1/(n:ℝ))/2) atTop (𝓝 ((R:ℝ)/2)) := by
    simpa only [sub_zero] using (hA.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (hA.div_const 2) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have he := (floor_half_bounds (A n)).1
    rw [← sub_div,div_div, mul_comm (n:ℝ) 2,← div_div]
    apply div_le_div_of_nonneg_right _ hn'.le
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by
      simpa [inputDegree,A,mul_comm] using he)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have he := (floor_half_bounds (A n)).2
    rw [div_div,mul_comm (n:ℝ) 2,← div_div]
    apply div_le_div_of_nonneg_right _ hn'.le
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by
      simpa [inputDegree,A,mul_comm] using he)

end FibFrame.Gates
