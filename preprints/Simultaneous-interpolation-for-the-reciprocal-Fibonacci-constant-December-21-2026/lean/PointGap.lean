module

public import PointsMirror

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Thin FibonacciMass Finset
open scoped goldenRatio
namespace FibFrame.Gates
open Packed

private theorem root_gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, z^48 = 1 → z ≠ 1 → δ ≤ ‖1-z‖ := by
  classical
  let s := ((X^48 - 1 : ℂ[X]).roots.toFinset).erase 1
  have pos : ∀ z ∈ s, 0 < ‖(1:ℂ)-z‖ := by
    intro z hz
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hz).1.symm)
  have sub : ∀ z : ℂ, z^48 = 1 → z ≠ 1 → z ∈ s := by
    intro z hz hn
    apply mem_erase.mpr
    refine ⟨hn,Multiset.mem_toFinset.mpr ?_⟩
    have hp : (X^48 - 1 : ℂ[X]) ≠ 0 := by
      simpa using (monic_X_pow_sub_C (1:ℂ) (by decide : (48:ℕ) ≠ 0)).ne_zero
    rw [mem_roots hp,IsRoot,eval_sub,eval_pow,eval_X,eval_one,hz,sub_self]
  by_cases hs : s.Nonempty
  · obtain ⟨z,hz,he⟩ := exists_min_image s (fun w => ‖1-w‖) hs
    exact ⟨_,pos _ hz,fun w hw hn => he _ (sub w hw hn)⟩
  · exact ⟨1,one_pos,fun w hw hn => (hs ⟨_,sub w hw hn⟩).elim⟩

private theorem gap_ordered {δ : ℝ} (hδ : ∀ z : ℂ, z^48 = 1 → z ≠ 1 → δ ≤ ‖1-z‖)
    {b c : Cell} (hb : allowed b.1 b.2) (hc : allowed c.1 c.2)
    (i : Fiber b) (j : Fiber c) (hne : point b i ≠ point c j)
    (hle : pointLevel c ≤ pointLevel b) :
    min δ (1 - Real.exp (-(jetPhiLog/24))) * ‖point b i‖ ≤ ‖point b i - point c j‖ := by
  have hx := point_ne hb i
  rcases hle.eq_or_lt with h|h
  · have he : (point c j / point b i)^48 = 1 := by
      rw [div_pow,point_power hc,point_power hb,h,div_self]
      exact zpow_ne_zero _ ((map_ne_zero_iff _ plusComplex.injective).mpr τ_ne)
    have hu := hδ _ he (fun ha => hne ((div_eq_one_iff_eq hx).mp ha).symm)
    apply (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hu) (norm_nonneg _)).trans
    rw [← norm_mul,sub_mul,one_mul,div_mul_cancel₀ _ hx]
  · have hl : (pointLevel c:ℝ) + 1 ≤ (pointLevel b:ℝ) := by exact_mod_cast h
    rw [point_level hc,point_level hb] at hl
    have hw : ‖point c j‖ ≤ Real.exp (-(jetPhiLog/24))*‖point b i‖ := by
      rw [point_norm hc,point_norm hb,← Real.exp_add,Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hl jetPhiLog_pos.le]
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
    rw [sub_mul,one_mul]
    exact (sub_le_sub_left hw _).trans (norm_sub_norm_le _ _)

def Separated (K : ℝ) : Prop :=
  ∀ {b c : Cell}, allowed b.1 b.2 → allowed c.1 c.2 →
    ∀ i : Fiber b, ∀ j : Fiber c, point b i ≠ point c j →
      Real.exp (jetPhiLog * |signedRadius b - signedRadius c| - K) ≤
        ‖point b i - point c j‖ * ‖(point b i)⁻¹-(point c j)⁻¹‖

private theorem paired_gap_ordered {δ : ℝ} (hδ : 0 < δ)
    {b c : Cell} (hb : allowed b.1 b.2) (hc : allowed c.1 c.2)
    (i : Fiber b) (j : Fiber c) (hle : pointLevel c ≤ pointLevel b)
    (hd : δ * ‖point b i‖ ≤ ‖point b i - point c j‖) :
    Real.exp (jetPhiLog * |signedRadius b - signedRadius c| - -Real.log (δ^2)) ≤
        ‖point b i - point c j‖ * ‖(point b i)⁻¹-(point c j)⁻¹‖ := by
  have hl : (pointLevel c:ℝ) ≤ (pointLevel b:ℝ) := by exact_mod_cast hle
  rw [point_level hb,point_level hc] at hl
  have hx := norm_pos_iff.mpr (point_ne hb i)
  have hy := norm_pos_iff.mpr (point_ne hc j)
  rw [inv_sub_inv (point_ne hb i) (point_ne hc j),norm_div,norm_mul,norm_sub_rev (point c j),
    ← mul_div_assoc,le_div_iff₀ (mul_pos hx hy)]
  apply le_trans _ (mul_self_le_mul_self (by positivity) hd)
  rw [abs_of_nonneg (by linarith : 0 ≤ signedRadius b - signedRadius c),
    sub_neg_eq_add,Real.exp_add,Real.exp_log (sq_pos_of_pos hδ),
    mul_sub,Real.exp_sub,point_norm hb,point_norm hc]
  field_simp
  exact le_rfl

theorem exists_separated : ∃ K : ℝ, 0 < K ∧ Separated K := by
  obtain ⟨δ,hδ,h⟩ := root_gap
  let d := min δ (1 - Real.exp (-(jetPhiLog/24)))
  have hd : 0 < d := lt_min hδ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by have := jetPhiLog_pos; linarith)))
  have hd' : d < 1 := (min_le_right _ _).trans_lt (sub_lt_self _ (Real.exp_pos _))
  refine ⟨-Real.log (d^2),neg_pos.mpr (Real.log_neg (sq_pos_of_pos hd) (by nlinarith)),?_⟩
  intro b c hb hc i j hn
  rcases le_total (pointLevel c) (pointLevel b) with hl|hl
  · exact paired_gap_ordered hd hb hc i j hl (gap_ordered h hb hc i j hn hl)
  · rw [abs_sub_comm,norm_sub_rev,norm_sub_rev (point b i)⁻¹]
    exact paired_gap_ordered hd hc hb j i hl (gap_ordered h hc hb j i hn.symm hl)

end FibFrame.Gates
