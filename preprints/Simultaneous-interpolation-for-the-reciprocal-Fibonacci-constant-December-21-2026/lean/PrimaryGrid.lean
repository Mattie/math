module

public import MassMean

@[expose] public section

noncomputable section
namespace FibonacciPrimary
open Finset Filter Topology FibonacciMass
open FibonacciSpacing.Numeric

def gridStart (n : ℕ) : ℕ := ⌈(f:ℝ)*(n:ℝ)/2⌉₊
def gridStop (n : ℕ) : ℕ := ⌊(g:ℝ)*(n:ℝ)/2⌋₊
def gridCount (n : ℕ) : ℕ := gridStop n+1-gridStart n
def gap : ℝ := (g:ℝ)-(f:ℝ)
theorem gap_pos : 0 < gap := by norm_num [gap,g,f,l,r]

def gridStep (n : ℕ) : ℝ := 2/((n:ℝ)*gap)
def gridOffset (n : ℕ) : ℝ := (2*(gridStart n:ℝ)/(n:ℝ)-(f:ℝ))/gap
def gridPoint (n j : ℕ) : ℝ := gridOffset n + gridStep n*(j:ℝ)

theorem gridPoint_formula {n : ℕ} (hn : 0 < n) (j : ℕ) :
    gridPoint n j = (2*((gridStart n+j:ℕ):ℝ)/(n:ℝ)-(f:ℝ))/gap := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold gridPoint gridOffset gridStep
  push_cast
  field_simp [hp, gap_pos.ne']
  ring

theorem gridPoint_unit {n j : ℕ} (hn : 0 < n) (hj : j < gridCount n) :
    0 ≤ gridPoint n j ∧ gridPoint n j ≤ 1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (f:ℝ)*(n:ℝ)/2 ≤ (gridStart n:ℝ) := Nat.le_ceil _
  have hj' : gridStart n+j ≤ gridStop n := by unfold gridCount at hj; omega
  have h2 : ((gridStart n+j:ℕ):ℝ) ≤ (g:ℝ)*(n:ℝ)/2 := by
    have hg : (0:ℝ) ≤ (g:ℝ) := by norm_num [g,r]
    have hh : ((gridStart n+j:ℕ):ℝ) ≤ (gridStop n:ℝ) := by exact_mod_cast hj'
    exact hh.trans
      (Nat.floor_le (div_nonneg (mul_nonneg hg hp.le) (by norm_num)))
  have hd1 : (f:ℝ) ≤ 2*((gridStart n+j:ℕ):ℝ)/(n:ℝ) := by
    apply (le_div_iff₀ hp).mpr
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hd2 : 2*((gridStart n+j:ℕ):ℝ)/(n:ℝ) ≤ (g:ℝ) :=
    (div_le_iff₀ hp).mpr (by linarith)
  rw [gridPoint_formula hn]
  exact ⟨div_nonneg (sub_nonneg.mpr hd1) gap_pos.le,
    (div_le_iff₀ gap_pos).mpr (by unfold gap; linarith)⟩

theorem gridOffset_lim : Tendsto gridOffset atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ => (2/gap)*(1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (2/gap)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := Nat.le_ceil ((f:ℝ)*(n:ℝ)/2)
    unfold gridOffset gridStart
    apply div_nonneg _ gap_pos.le
    apply sub_nonneg.mpr ((le_div_iff₀ hp).mpr ?_)
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := Nat.ceil_lt_add_one (show 0 ≤ (f:ℝ)*(n:ℝ)/2 by
      exact div_nonneg (mul_nonneg (by norm_num [f,l]) hp.le) (by norm_num))
    unfold gridOffset gridStart
    have he : ((2/gap)*(1/(n:ℝ)))*gap = 2/(n:ℝ) := by field_simp [hp.ne',gap_pos.ne']
    apply (div_le_iff₀ gap_pos).mpr
    rw [he]
    have hh : 2*(⌈(f:ℝ)*(n:ℝ)/2⌉₊:ℝ)/(n:ℝ) ≤ (f:ℝ)+2/(n:ℝ) := by
      apply (div_le_iff₀ hp).mpr
      rw [add_mul, div_mul_cancel₀ _ hp.ne']
      linarith
    linarith

theorem gridStep_lim : Tendsto gridStep atTop (𝓝 0) := by
  have hz := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (2/gap)
  have h : Tendsto (fun n : ℕ => (2/gap)*(1/(n:ℝ))) atTop (𝓝 0) := by simpa using hz
  exact h.congr' (Eventually.of_forall fun n => by unfold gridStep; ring)

theorem gridCount_lim : Tendsto (fun n : ℕ => (gridCount n:ℝ)/(n:ℝ)) atTop (𝓝 (gap/2)) := by
  have hz := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have hlo : Tendsto (fun n : ℕ => gap/2-1/(n:ℝ)) atTop (𝓝 (gap/2)) := by
    simpa using tendsto_const_nhds.sub hz
  have hhi : Tendsto (fun n : ℕ => gap/2+1/(n:ℝ)) atTop (𝓝 (gap/2)) := by
    simpa using tendsto_const_nhds.add hz
  have hnlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ gap*(n:ℝ)/2 := by
    obtain ⟨K,hK⟩ := exists_nat_gt (2/gap)
    filter_upwards [eventually_ge_atTop K] with n hn
    have hs := (div_lt_iff₀ gap_pos).mp hK
    have h := mul_le_mul_of_nonneg_right (show (K:ℝ) ≤ n by exact_mod_cast hn) gap_pos.le
    linarith
  have hf : 0 ≤ (f:ℝ) := by norm_num [f,l]
  have hg : 0 ≤ (g:ℝ) := by norm_num [g,r]
  have herr : ∀ᶠ n : ℕ in atTop,
      gap*(n:ℝ)/2-1 ≤ (gridCount n:ℝ) ∧ (gridCount n:ℝ) ≤ gap*(n:ℝ)/2+1 := by
    filter_upwards [hnlarge] with n hn
    have hnf := div_nonneg (mul_nonneg hf (Nat.cast_nonneg n)) (show (0:ℝ) ≤ 2 by norm_num)
    have hng := div_nonneg (mul_nonneg hg (Nat.cast_nonneg n)) (show (0:ℝ) ≤ 2 by norm_num)
    have hstartL : (f:ℝ)*(n:ℝ)/2 ≤ (gridStart n:ℝ) := Nat.le_ceil _
    have hstartU : (gridStart n:ℝ) < (f:ℝ)*(n:ℝ)/2+1 := Nat.ceil_lt_add_one hnf
    have hstopL : (g:ℝ)*(n:ℝ)/2 < (gridStop n:ℝ)+1 := Nat.lt_floor_add_one _
    have hstopU : (gridStop n:ℝ) ≤ (g:ℝ)*(n:ℝ)/2 := Nat.floor_le hng
    have hh : gridStart n ≤ gridStop n+1 := by
      exact_mod_cast (show (gridStart n:ℝ) ≤ (gridStop n:ℝ)+1 by unfold gap at hn; linarith)
    unfold gridCount gap
    rw [Nat.cast_sub hh, Nat.cast_add, Nat.cast_one]
    unfold gap at hn
    constructor <;> linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [herr, eventually_gt_atTop (0:ℕ)] with n h hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith [h.1]
  · filter_upwards [herr, eventually_gt_atTop (0:ℕ)] with n h hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith [h.2]

theorem gridScale_lim :
    Tendsto (fun n : ℕ => gridStep n * (gridCount n:ℝ)) atTop (𝓝 1) := by
  have h := gridCount_lim.const_mul (2/gap)
  rw [show (2/gap)*(gap/2)=1 by field_simp [gap_pos.ne']] at h
  exact h.congr' (Eventually.of_forall fun n => by unfold gridStep; ring)

end FibonacciPrimary
