module

public import LevelRamps
public import LevelCounting
public import Radius

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology
open FibonacciSpacing.Numeric

theorem fee_ramp_upper (J : ℕ) (I : ℝ) :
    (∑ j ∈ range J, ramp ((j:ℝ)-I)) ≤ rampPrimitive (ramp ((J:ℝ)-I)) := by
  rw [← sum_range_reflect (fun j => ramp ((j:ℝ)-I)) J]
  refine (sum_le_sum fun j hj => ramp_mono ?_).trans (ramp_sum_le J ((J:ℝ)-I))
  have he : ((J-1-j:ℕ):ℝ) ≤ (J:ℝ)-(j:ℝ) := by
    have h := mem_range.mp hj
    rw [Nat.cast_sub (by omega : j ≤ J-1),Nat.cast_sub (by omega : 1 ≤ J),Nat.cast_one]
    linarith
  linarith

theorem min_sum_lower {ι : Type*} (S : Finset ι) (t : ι → ℕ) (J : ℕ) (I : ℝ)
    (hJ : ∀ i ∈ S, (t i:ℝ) < I → J ≤ t i)
    (hDistinct : ∀ i ∈ S, ∀ k ∈ S, (t i:ℝ) < I → (t k:ℝ) < I → t i=t k → i=k) :
    let A := min ((J:ℝ)+S.card) I
    (S.card:ℝ)*A-rampPrimitive (ramp (A-(J:ℝ))) ≤ ∑ i ∈ S, min (t i:ℝ) I := by
  dsimp only
  let A := min ((J:ℝ)+S.card) I
  change (S.card:ℝ)*A-rampPrimitive (ramp (A-(J:ℝ))) ≤ _
  have hAI : A ≤ I := min_le_right _ _
  have hm (z : ℕ) : ((S.filter fun i => (t i:ℝ)<A).filter fun i => t i=z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    obtain ⟨⟨hiS,hiI⟩,hiz⟩ := mem_filter.mp hi |>.imp_left mem_filter.mp
    obtain ⟨⟨hkS,hkI⟩,hkz⟩ := mem_filter.mp hk |>.imp_left mem_filter.mp
    exact hDistinct i hiS k hkS (hiI.trans_le hAI) (hkI.trans_le hAI) (hiz.trans hkz.symm)
  have hd := finite_ramp_deficit S t J 1 A (fun i hi h => hJ i hi (h.trans_le hAI)) hm
  rw [Nat.cast_one,one_mul] at hd
  have he (i : ι) : A - ramp (A-(t i:ℝ)) ≤ min (t i:ℝ) I := by
    apply le_min
    · have h := le_ramp (A-(t i:ℝ))
      linarith
    · have h := ramp_nonneg (A-(t i:ℝ))
      linarith
  have hs := sum_le_sum (s:=S) (fun i _ => he i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hs
  linarith

theorem clipped_balance {J m I : ℝ} (hJ : 0 ≤ J) (hm : 0 ≤ m) (hI : 0 ≤ I) :
    let A := min (J+m) I
    rampPrimitive (ramp (J-I)) - (m*A-rampPrimitive (ramp (A-J))) ≤
      -J*m-m^2/2+ramp (J+m-I)^2/2+(J+m) := by
  dsimp only
  by_cases h₁ : I ≤ J
  · have h₂ : I ≤ J+m := by linarith
    rw [min_eq_right h₂,ramp_of_nonneg (sub_nonneg.mpr h₁),
      ramp_of_nonpos (sub_nonpos.mpr h₁),ramp_of_nonneg (sub_nonneg.mpr h₂)]
    unfold rampPrimitive
    nlinarith
  · have h₁' : J ≤ I := le_of_not_ge h₁
    by_cases h₂ : I ≤ J+m
    · rw [min_eq_right h₂,ramp_of_nonpos (sub_nonpos.mpr h₁'),
        ramp_of_nonneg (sub_nonneg.mpr h₁'),ramp_of_nonneg (sub_nonneg.mpr h₂)]
      unfold rampPrimitive
      nlinarith
    · have h₂' : J+m ≤ I := le_of_not_ge h₂
      rw [min_eq_left h₂',ramp_of_nonpos (by linarith : J-I ≤ 0),
        ramp_of_nonneg (by linarith : 0 ≤ J+m-J),ramp_of_nonpos (sub_nonpos.mpr h₂')]
      unfold rampPrimitive
      nlinarith

theorem active_fee_loss (n y : ℕ) (t : RootIndex n → ℕ)
    (hJ : ∀ i ∈ band n false, t i < negCap n (radialFloor i) → jetLength n ≤ t i)
    (hDistinct : ∀ i ∈ band n false, ∀ k ∈ band n false,
      t i=t k → t i < negCap n (radialFloor i) → t k < negCap n (radialFloor k) → i=k) :
    (∑ t' ∈ range (jetLength n), ramp ((t':ℝ)-iLevel n y)) -
      (∑ i ∈ active n y, min (t i:ℝ) (iLevel n y)) ≤
        -(jetLength n:ℝ)*(activeCount n y:ℝ)-(activeCount n y:ℝ)^2/2+
        ramp ((jetLength n:ℝ)+activeCount n y-iLevel n y)^2/2+
          ((jetLength n:ℝ)+activeCount n y) := by
  let J := jetLength n
  let S := active n y
  let I := iLevel n y
  have hs (i : RootIndex n) (hi : i ∈ S) (h : (t i:ℝ) < I) : t i < negCap n (radialFloor i) := by
    have hyv := (mem_filter.mp hi).2
    have hmono : I ≤ iLevel n (radialFloor i) := iLevel_mono n hyv.le
    exact (Nat.lt_ceil.mpr (h.trans_le hmono))
  have hLow := min_sum_lower S t J I
    (fun i hi h => hJ i (mem_filter.mp hi).1 (hs i hi h))
    (fun i hi k hk h1 h2 he => hDistinct i (mem_filter.mp hi).1 k (mem_filter.mp hk).1 he
      (hs i hi h1) (hs k hk h2))
  have hHigh := fee_ramp_upper J I
  have hMid := clipped_balance (Nat.cast_nonneg (α:=ℝ) J) (Nat.cast_nonneg (α:=ℝ) S.card) (iLevel_nonneg n y)
  exact (sub_le_sub hHigh hLow).trans hMid

theorem bLevel_as_ramp (n y : ℕ) :
    bLevel n y = ramp ((jetLength n:ℝ)+negCount n-negK*y)/2 := by
  unfold bLevel ramp
  rw [← max_div_div_right (by norm_num : (0:ℝ) ≤ 2),zero_div]

theorem eventually_b_end :
    ∀ᶠ n : ℕ in atTop, bLevel n ⌊(c:ℝ)*(n:ℝ)⌋₊ = 0 := by
  have hC := (tendsto_nat_floor_mul_div_atTop (R:=ℝ) (by norm_num [c] : 0 ≤ (c:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hi : (j:ℝ)+(d:ℝ) < negK*(c:ℝ) := by
    norm_num [j,d,neg,c,FibonacciSpacing.Numeric.e,v,negK]
  have hN : Tendsto (fun n : ℕ => (negCount n:ℝ)/(n:ℝ)) atTop (𝓝 (d:ℝ)) := by
    simpa only [Bool.false_eq_true,ite_false,negCount] using band_card_lim false
  have he := (jetLength_lim.add hN).eventually_lt (hC.const_mul negK) hi
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  change (jetLength n:ℝ)/(n:ℝ)+(negCount n:ℝ)/(n:ℝ) <
    negK*(((⌊(c:ℝ)*(n:ℝ)⌋₊:ℕ):ℝ)/(n:ℝ)) at hn
  rw [← add_div,← mul_div_assoc] at hn
  have h1 := (div_lt_div_iff_of_pos_right hn').mp hn
  unfold bLevel
  rw [max_eq_left (by linarith)]

theorem active_residual_upper {n : ℕ} (hn : bLevel n ⌊(c:ℝ)*(n:ℝ)⌋₊ = 0) (y : ℕ) :
    ramp ((jetLength n:ℝ)+activeCount n y-iLevel n y) ≤ bLevel n y+100 := by
  let e := ⌊(c:ℝ)*(n:ℝ)⌋₊
  have h (k : ℕ) (hk : k ≤ e) :
      ramp ((jetLength n:ℝ)+activeCount n k-iLevel n k) ≤ bLevel n k+100 := by
    have hk' : (k:ℝ) ≤ (c:ℝ)*(n:ℝ) :=
      (by exact_mod_cast hk : (k:ℝ) ≤ (e:ℝ)).trans
        (Nat.floor_le (mul_nonneg (by norm_num [c]) (Nat.cast_nonneg n)))
    have hl := negCount_lower hk'
    have h1 : (activeCount n k:ℝ)+lowerCount n k=negCount n := by exact_mod_cast active_count_add n k
    have hb : ((jetLength n:ℝ)+negCount n-negK*k)/2 ≤ bLevel n k := le_max_right _ _
    have hb' := bLevel_nonneg n k
    unfold ramp iLevel
    apply max_le
    · linarith
    · unfold negK at hb
      linarith
  by_cases hy : y ≤ e
  · exact h y hy
  · have hy' : e ≤ y := le_of_not_ge hy
    have hEy := active_count_anti n hy'
    have hEy' : (activeCount n y:ℝ) ≤ activeCount n e := by exact_mod_cast hEy
    have hIy := iLevel_mono n hy'
    have hh := h e le_rfl
    rw [hn] at hh
    exact (ramp_mono (by linarith)).trans (hh.trans (by linarith [bLevel_nonneg n y]))

end FibFrame.Gates
