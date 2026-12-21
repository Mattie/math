module

public import MassCrossRamp
public import PrimaryParity

@[expose] public section

noncomputable section
namespace FibonacciMassCross.Residue
open Finset Filter Topology FibonacciPrimary MeasureScout.Density

theorem primary_even_asymp : asymp (primaryPrefix (fun d => d%2=0)) (c/3) := by
  have h₀ : asymp (primaryPrefix Even) (c/3) := by
    apply primary_asymp_of_atom
    have h := E_asymp.add (normalized_totient_error Even)
    rw [add_zero] at h
    exact h.congr' (Eventually.of_forall fun n => by simp [ratio, E, sub_div])
  have heq : primaryPrefix (fun d => d%2=0) = primaryPrefix Even := by
    funext n
    unfold primaryPrefix
    have hf : (Ioc 0 n).filter (fun d => d%2=0) = (Ioc 0 n).filter Even := by
      ext d
      simp only [mem_filter,Nat.even_iff]
    rw [hf]
  rw [heq]
  exact h₀

variable (P : ℕ → Prop) [DecidablePred P] {c₁ : ℝ}

def atom (d : ℕ) : ℝ := if P d then primaryAtom d else 0

theorem nonneg (d : ℕ) : 0 ≤ atom P d := by
  unfold atom
  split
  · exact primaryAtom_nonneg d
  · exact le_rfl

def weighted (A L : ℝ) (K D n : ℕ) :=
  ∑ d ∈ Ioc D (K*n), atom P d*rankRamp A L n d

theorem filter_prefix_eq (N : ℕ) : primaryPrefix P N = ∑ d ∈ Ioc 0 N,atom P d := by
  simp [primaryPrefix,atom,sum_filter]

theorem prefix_lim (hP : asymp (primaryPrefix P) c₁) :
    Tendsto (fun N : ℕ => (∑ d ∈ Ioc 0 N,atom P d*((N:ℝ)-(d:ℝ)))/(N:ℝ)^3)
      atTop (𝓝 (c₁/3)) := by
  simpa only [ramp_discrete,← filter_prefix_eq] using sum_prefix_lim hP

theorem prefix_floor_ratio (hP : asymp (primaryPrefix P) c₁) {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    Tendsto (fun n : ℕ => primaryPrefix P (rampCut A L n)/(n:ℝ)^2) atTop
      (𝓝 (c₁*(L*A)^2)) := by
  have hh : Tendsto (fun n : ℕ => primaryPrefix P n/(n:ℝ)^2) atTop (𝓝 c₁) := hP
  have hN := rampCut_atTop A L hA hL
  have h := (hh.comp hN).mul ((rampCut_ratio A L hA hL).pow 2)
  refine h.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (0:ℕ))] with n hn
  change primaryPrefix P (rampCut A L n)/(rampCut A L n:ℝ)^2*((rampCut A L n:ℝ)/(n:ℝ))^2 =
    primaryPrefix P (rampCut A L n)/(n:ℝ)^2
  have hNpos : (rampCut A L n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem ramp_floor_ratio (hP : asymp (primaryPrefix P) c₁) {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    Tendsto (fun n : ℕ =>
      (∑ d ∈ Ioc 0 (rampCut A L n),atom P d*((rampCut A L n:ℝ)-(d:ℝ)))/(n:ℝ)^3)
      atTop (𝓝 (c₁/3*(L*A)^3)) := by
  have hN := rampCut_atTop A L hA hL
  have h := ((prefix_lim P hP).comp hN).mul ((rampCut_ratio A L hA hL).pow 3)
  refine h.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (0:ℕ))] with n hn
  have hNpos : (rampCut A L n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (∑ d ∈ Ioc 0 (rampCut A L n),atom P d*((rampCut A L n:ℝ)-(d:ℝ))) /
    (rampCut A L n:ℝ)^3*((rampCut A L n:ℝ)/(n:ℝ))^3 =
      (∑ d ∈ Ioc 0 (rampCut A L n),atom P d*((rampCut A L n:ℝ)-(d:ℝ)))/(n:ℝ)^3
  field_simp

theorem weightedRamp_full_eq {A L : ℝ} {K n : ℕ}
    (hA : 0 < A) (hL : 0 < L) (hK : L*A ≤ (K:ℝ)) :
    weighted P A L K 0 n =
      (∑ d ∈ Ioc 0 (rampCut A L n), atom P d*((rampCut A L n:ℝ)-(d:ℝ)))/L +
      ((n:ℝ)*A-(rampCut A L n:ℝ)/L)*primaryPrefix P (rampCut A L n) := by
  let B := rampCut A L n
  have hB : B ≤ K*n := rampCut_le hK
  let F (d : ℕ) := atom P d*rankRamp A L n d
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
      F d = atom P d*((B:ℝ)-(d:ℝ))/L+((n:ℝ)*A-(B:ℝ)/L)*atom P d := by
    have hB' : (B:ℝ) ≤ L*A*(n:ℝ) := Nat.floor_le (mul_nonneg (mul_nonneg hL.le hA.le) (Nat.cast_nonneg n))
    have hd' : (d:ℝ) ≤ B := by exact_mod_cast (mem_Ioc.mp hd).2
    have hh : (d:ℝ)/L ≤ (n:ℝ)*A := (div_le_iff₀ hL).mpr (by
      linarith only [hd',hB',show (n:ℝ)*A*L = L*A*n by ring])
    simp only [F,rankRamp,max_eq_right (sub_nonneg.mpr hh)]
    ring
  unfold weighted
  change ∑ d ∈ Ioc 0 (K*n),F d = _
  rw [← he,sum_congr rfl hf,sum_add_distrib,← sum_div,← mul_sum,← filter_prefix_eq]

theorem floor_residual_vanish (hP : asymp (primaryPrefix P) c₁) {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    Tendsto (fun n : ℕ => (((n:ℝ)*A-(rampCut A L n:ℝ)/L)*primaryPrefix P (rampCut A L n))/(n:ℝ)^3)
      atTop (𝓝 0) := by
  have h := (((tendsto_const_nhds (x:=A)).sub ((rampCut_ratio A L hA hL).div_const L)).mul
    (prefix_floor_ratio P hP hA hL))
  have he : (A-L*A/L)*(c₁*(L*A)^2)=0 := by field_simp; ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (A-(rampCut A L n:ℝ)/(n:ℝ)/L)*(primaryPrefix P (rampCut A L n)/(n:ℝ)^2) = _
  field_simp

theorem weightedRamp_full_lim (hP : asymp (primaryPrefix P) c₁) {A L : ℝ} {K : ℕ}
    (hA : 0 < A) (hL : 0 < L) (hK : L*A ≤ (K:ℝ)) :
    Tendsto (fun n : ℕ => weighted P A L K 0 n/(n:ℝ)^3) atTop
      (𝓝 (c₁*L^2*A^3/3)) := by
  have h := ((ramp_floor_ratio P hP hA hL).div_const L).add (floor_residual_vanish P hP hA hL)
  simp only [add_zero] at h
  have he : c₁/3*(L*A)^3/L = c₁*L^2*A^3/3 := by
    field_simp
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change _ = weighted P A L K 0 n/(n:ℝ)^3
  rw [weightedRamp_full_eq P hA hL hK]
  ring

theorem removed_ramp_vanish (A L : ℝ) (hA : 0 < A) (hL : 0 < L) (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ Ioc 0 D, atom P d*rankRamp A L n d)/(n:ℝ)^3) atTop (𝓝 0) := by
  have hδ := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have h := (hδ.pow 2).const_mul (A*primaryPrefix P D)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg
      (sum_nonneg fun d _ => mul_nonneg (nonneg P d) (le_max_left _ _)) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have he : (A*primaryPrefix P D)*(1/(n:ℝ))^2 = ((n:ℝ)*A*primaryPrefix P D)/(n:ℝ)^3 := by field_simp
    change _ ≤ (A*primaryPrefix P D)*(1/(n:ℝ))^2
    rw [he,filter_prefix_eq,mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro d _
    rw [mul_comm (n:ℝ) A,mul_comm ((A:ℝ)*(n:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (nonneg P d)
    apply max_le
    · positivity
    · nlinarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) d) hL.le]

theorem weightedRamp_lim (hP : asymp (primaryPrefix P) c₁) {A L : ℝ} {K : ℕ}
    (hA : 0 < A) (hL : 0 < L) (hK : L*A ≤ (K:ℝ)) (D : ℕ) :
    Tendsto (fun n : ℕ => weighted P A L K D n/(n:ℝ)^3) atTop
      (𝓝 (c₁*L^2*A^3/3)) := by
  have hK' : 0 < K := by exact_mod_cast (mul_pos hL hA).trans_le hK
  have h := (weightedRamp_full_lim P hP hA hL hK).sub (removed_ramp_vanish P A L hA hL D)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop D] with n hn
  have he : D ≤ K*n := hn.trans (by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ K by omega))
  have hh := sum_Ioc_consecutive (fun d => atom P d*rankRamp A L n d) (Nat.zero_le D) he
  change weighted P A L K 0 n/(n:ℝ)^3-
    (∑ d ∈ Ioc 0 D,atom P d*rankRamp A L n d)/(n:ℝ)^3 = _
  rw [← sub_div]
  unfold weighted
  rw [← hh,add_sub_cancel_left]

end FibonacciMassCross.Residue
