module

public import MassCrossPrefix

@[expose] public section

noncomputable section
namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary

def rampCut (A L : ℝ) (n : ℕ) := ⌊L*A*(n:ℝ)⌋₊
def rankRamp (A L : ℝ) (n d : ℕ) := max 0 ((n:ℝ)*A-(d:ℝ)/L)
def weightedRamp (A L : ℝ) (K D n : ℕ) :=
  ∑ d ∈ Ioc D (K*n), primaryAtom d*rankRamp A L n d

theorem rampCut_ratio (A L : ℝ) (hA : 0 < A) (hL : 0 < L) :
    Tendsto (fun n : ℕ => (rampCut A L n:ℝ)/(n:ℝ)) atTop (𝓝 (L*A)) :=
  (tendsto_nat_floor_mul_div_atTop (R:=ℝ) (mul_nonneg hL.le hA.le)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem rampCut_atTop (A L : ℝ) (hA : 0 < A) (hL : 0 < L) :
    Tendsto (rampCut A L) atTop atTop :=
  tendsto_nat_floor_mul_atTop (L*A) (mul_pos hL hA)

theorem rampCut_le {A L : ℝ} {K n : ℕ} (hK : L*A ≤ (K:ℝ)) :
    rampCut A L n ≤ K*n := by
  apply Nat.floor_le_of_le
  exact_mod_cast (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α:=ℝ) n))

theorem prefix_floor_ratio {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    Tendsto (fun n : ℕ => rankPrefix (rampCut A L n)/(n:ℝ)^2) atTop
      (𝓝 (MeasureScout.Density.c*(L*A)^2)) := by
  have hh : Tendsto (fun n : ℕ => rankPrefix n/(n:ℝ)^2) atTop (𝓝 MeasureScout.Density.c) := prefix_asymp
  have hN := rampCut_atTop A L hA hL
  have h := (hh.comp hN).mul ((rampCut_ratio A L hA hL).pow 2)
  refine h.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (0:ℕ))] with n hn
  change rankPrefix (rampCut A L n)/(rampCut A L n:ℝ)^2*((rampCut A L n:ℝ)/(n:ℝ))^2 =
    rankPrefix (rampCut A L n)/(n:ℝ)^2
  have hNpos : (rampCut A L n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem ramp_floor_ratio {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    Tendsto (fun n : ℕ =>
      (∑ d ∈ Ioc 0 (rampCut A L n),primaryAtom d*((rampCut A L n:ℝ)-(d:ℝ)))/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c/3*(L*A)^3)) := by
  have hN := rampCut_atTop A L hA hL
  have h := (ramp_prefix_lim.comp hN).mul ((rampCut_ratio A L hA hL).pow 3)
  refine h.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (0:ℕ))] with n hn
  have hNpos : (rampCut A L n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (∑ d ∈ Ioc 0 (rampCut A L n),primaryAtom d*((rampCut A L n:ℝ)-(d:ℝ))) /
    (rampCut A L n:ℝ)^3*((rampCut A L n:ℝ)/(n:ℝ))^3 =
      (∑ d ∈ Ioc 0 (rampCut A L n),primaryAtom d*((rampCut A L n:ℝ)-(d:ℝ)))/(n:ℝ)^3
  field_simp

theorem weightedRamp_full_eq {A L : ℝ} {K n : ℕ}
    (hA : 0 < A) (hL : 0 < L) (hK : L*A ≤ (K:ℝ)) :
    weightedRamp A L K 0 n =
      (∑ d ∈ Ioc 0 (rampCut A L n), primaryAtom d*((rampCut A L n:ℝ)-(d:ℝ)))/L +
      ((n:ℝ)*A-(rampCut A L n:ℝ)/L)*rankPrefix (rampCut A L n) := by
  let B := rampCut A L n
  have hB : B ≤ K*n := rampCut_le hK
  let F (d : ℕ) := primaryAtom d*rankRamp A L n d
  have he := sum_Ioc_consecutive F (Nat.zero_le B) hB
  have hzero : ∑ d ∈ Ioc B (K*n),F d = 0 := by
    apply sum_eq_zero
    intro d hd
    have hlt := (mem_Ioc.mp hd).1
    have hh : L*A*(n:ℝ) < (d:ℝ) := by
      apply (Nat.floor_lt (mul_nonneg (mul_nonneg hL.le hA.le) (Nat.cast_nonneg n))).mp
      exact hlt
    have hle : (n:ℝ)*A-(d:ℝ)/L ≤ 0 := by
      have hh' : (n:ℝ)*A < (d:ℝ)/L := (lt_div_iff₀ hL).mpr (by
        linarith only [hh,show (n:ℝ)*A*L = L*A*n by ring])
      linarith
    simp [F,rankRamp,max_eq_left hle]
  rw [hzero,add_zero] at he
  have hf (d : ℕ) (hd : d ∈ Ioc 0 B) :
      F d = primaryAtom d*((B:ℝ)-(d:ℝ))/L+((n:ℝ)*A-(B:ℝ)/L)*primaryAtom d := by
    have hB' : (B:ℝ) ≤ L*A*(n:ℝ) := Nat.floor_le (mul_nonneg (mul_nonneg hL.le hA.le) (Nat.cast_nonneg n))
    have hd' : (d:ℝ) ≤ B := by exact_mod_cast (mem_Ioc.mp hd).2
    have hh : (d:ℝ)/L ≤ (n:ℝ)*A := (div_le_iff₀ hL).mpr (by
      linarith only [hd',hB',show (n:ℝ)*A*L = L*A*n by ring])
    simp only [F,rankRamp,max_eq_right (sub_nonneg.mpr hh)]
    ring
  unfold weightedRamp
  change ∑ d ∈ Ioc 0 (K*n),F d = _
  rw [← he,sum_congr rfl hf,sum_add_distrib,← sum_div,← mul_sum,← prefix_eq]

theorem floor_residual_vanish {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    Tendsto (fun n : ℕ => (((n:ℝ)*A-(rampCut A L n:ℝ)/L)*rankPrefix (rampCut A L n))/(n:ℝ)^3)
      atTop (𝓝 0) := by
  have h := (((tendsto_const_nhds (x:=A)).sub ((rampCut_ratio A L hA hL).div_const L)).mul
    (prefix_floor_ratio hA hL))
  have he : (A-L*A/L)*(MeasureScout.Density.c*(L*A)^2)=0 := by field_simp; ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (A-(rampCut A L n:ℝ)/(n:ℝ)/L)*(rankPrefix (rampCut A L n)/(n:ℝ)^2) = _
  field_simp

theorem weightedRamp_full_lim {A L : ℝ} {K : ℕ}
    (hA : 0 < A) (hL : 0 < L) (hK : L*A ≤ (K:ℝ)) :
    Tendsto (fun n : ℕ => weightedRamp A L K 0 n/(n:ℝ)^3) atTop
      (𝓝 (MeasureScout.Density.c*L^2*A^3/3)) := by
  have h := ((ramp_floor_ratio hA hL).div_const L).add (floor_residual_vanish hA hL)
  simp only [add_zero] at h
  have he : MeasureScout.Density.c/3*(L*A)^3/L = MeasureScout.Density.c*L^2*A^3/3 := by
    field_simp
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change _ = weightedRamp A L K 0 n/(n:ℝ)^3
  rw [weightedRamp_full_eq hA hL hK]
  ring

theorem removed_ramp_vanish (A L : ℝ) (hA : 0 < A) (hL : 0 < L) (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ Ioc 0 D, primaryAtom d*rankRamp A L n d)/(n:ℝ)^3) atTop (𝓝 0) := by
  have hδ := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have h := (hδ.pow 2).const_mul (A*rankPrefix D)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg
      (sum_nonneg fun d _ => mul_nonneg (primaryAtom_nonneg d) (le_max_left _ _)) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have he : (A*rankPrefix D)*(1/(n:ℝ))^2 = ((n:ℝ)*A*rankPrefix D)/(n:ℝ)^3 := by field_simp
    change _ ≤ (A*rankPrefix D)*(1/(n:ℝ))^2
    rw [he,prefix_eq,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro d _
    rw [mul_comm (n:ℝ) A,mul_comm ((A:ℝ)*(n:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (primaryAtom_nonneg d)
    apply max_le
    · positivity
    · nlinarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) d) hL.le]

theorem weightedRamp_lim {A L : ℝ} {K : ℕ}
    (hA : 0 < A) (hL : 0 < L) (hK : L*A ≤ (K:ℝ)) (D : ℕ) :
    Tendsto (fun n : ℕ => weightedRamp A L K D n/(n:ℝ)^3) atTop
      (𝓝 (MeasureScout.Density.c*L^2*A^3/3)) := by
  have hK' : 0 < K := by exact_mod_cast (mul_pos hL hA).trans_le hK
  have h := (weightedRamp_full_lim hA hL hK).sub (removed_ramp_vanish A L hA hL D)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop D] with n hn
  have he : D ≤ K*n := hn.trans (by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ K by omega))
  have hh := sum_Ioc_consecutive (fun d => primaryAtom d*rankRamp A L n d) (Nat.zero_le D) he
  change weightedRamp A L K 0 n/(n:ℝ)^3-
    (∑ d ∈ Ioc 0 D,primaryAtom d*rankRamp A L n d)/(n:ℝ)^3 = _
  rw [← sub_div]
  unfold weightedRamp
  rw [← hh,add_sub_cancel_left]

end FibonacciMassCross
