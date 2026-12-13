module

public import LambertGap.RealTruncationBounds

@[expose] public section

/-! Positive real-axis nonvanishing and decay for the unequal shape. -/
namespace LambertGap.RootLocal

open Matrix Filter
open scoped Topology

private theorem unequal_abs_bounds {p : ℝ} (hp : 1 < p) (n : ℕ) :
    let E := realDecayExponent (mR := 9*n) (mC := 8*n) (h := 160*n)
      (fun i => i.val+3*n) (fun j => j.val+5*n)
    let D := unequalDeterminantValue n p (lambertValue p)
    D ≠ 0 ∧ |D| ≤ ((168*n).factorial : ℝ)*(160*n).factorial*(169*n).factorial *
      (p⁻¹)^E * ((1-p⁻¹)⁻¹)^(320*n) := by
  dsimp only
  let k := 9*n+(8*n+160*n)
  let g : Fin k ≃ Fin (unequalSize n) := finCongr (by unfold k unequalSize; omega)
  let rs : Fin (8*n+160*n) ≃ Fin (160*n+8*n) := finCongr (by omega)
  let cs : Fin (9*n+160*n) ≃ Fin (160*n+9*n) := finCongr (by omega)
  let r := (Equiv.sumCongr (Equiv.refl (Fin (9*n))) rs).trans (Origin.unequalRowEquiv n)
  let c := (Equiv.sumCongr (Equiv.refl (Fin (8*n))) cs).trans (Origin.unequalColEquiv n)
  let e := r.trans g.symm
  let f := c.trans g.symm
  let s := fun i : Fin (8*n+160*n) => i.val+3*n
  let t := fun i : Fin (9*n+160*n) => i.val+5*n
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h _
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have hR (i : Fin k) : Origin.signedLabels e s i = unequalRow n (g i) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [show g (e j) = r j by simp [e]]
    cases j with
    | inl j =>
      rw [Origin.signedLabels_inl]
      simpa [r] using (Origin.unequalRowEquiv_labels n (Sum.inl j)).symm
    | inr j =>
      rw [Origin.signedLabels_inr]
      simpa [r, rs, s, Origin.unequalRowLabels] using
        (Origin.unequalRowEquiv_labels n (Sum.inr (rs j))).symm
  have hC (i : Fin k) : Origin.signedLabels f t i = unequalCol n (g i) := by
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [show g (f j) = c j by simp [f]]
    cases j with
    | inl j =>
      rw [Origin.signedLabels_inl]
      simpa [c] using (Origin.unequalColEquiv_labels n (Sum.inl j)).symm
    | inr j =>
      rw [Origin.signedLabels_inr]
      simpa [c, cs, t, Origin.unequalColLabels] using
        (Origin.unequalColEquiv_labels n (Sum.inr (cs j))).symm
  have H := realBorderedDeterminant_bounds hp hs ht e f
  dsimp only at H
  simp only [hR,hC] at H
  have hD : (Matrix.of fun i j => borderedEntry p (lambertValue p)
      (unequalRow n (g i)) (unequalCol n (g j))).det =
      unequalDeterminantValue n p (lambertValue p) := by
    exact Matrix.det_submatrix_equiv_self g (Matrix.of fun i j =>
      borderedEntry p (lambertValue p) (unequalRow n i) (unequalCol n j))
  rw [hD, show (8*n+160*n).factorial = (168*n).factorial by congr 1; omega,
    show (9*n+160*n).factorial = (169*n).factorial by congr 1; omega,
    show 160*n+160*n = 320*n by omega] at H
  exact H

private theorem log_factorial_le_sq (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ)^2 := by
  by_cases hm : m = 0
  · simp [hm]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hF : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hpow : (m.factorial : ℝ) ≤ (m : ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
  calc
    _ ≤ Real.log ((m : ℝ)^m) := Real.log_le_log hF hpow
    _ = (m : ℝ)*Real.log m := Real.log_pow _ _
    _ ≤ (m : ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (le_trans (Real.log_le_sub_one_of_pos hm0) (by linarith)) hm0.le

private theorem log_unequalDeterminant_le {p : ℝ} (hp : 1 < p) (n : ℕ) :
    Real.log |unequalDeterminantValue n p (lambertValue p)| ≤
      -((1965199/3072000)*160^3*(n : ℝ)^3)*Real.log p +
      ((168 : ℝ)^2+160^2+169^2)*(n : ℝ)^2 + 320*n*Real.log ((1-p⁻¹)⁻¹) := by
  let E := realDecayExponent (mR := 9*n) (mC := 8*n) (h := 160*n)
    (fun i => i.val+3*n) (fun j => j.val+5*n)
  have h := unequal_abs_bounds hp n
  dsimp only at h
  have hq : 0 < p⁻¹ := inv_pos.mpr (by linarith)
  have hq1 := inv_lt_one_of_one_lt₀ hp
  have hC : 0 < (1-p⁻¹)⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
  have h₁ : (0 : ℝ) < (168*n).factorial := by exact_mod_cast Nat.factorial_pos _
  have h₂ : (0 : ℝ) < (160*n).factorial := by exact_mod_cast Nat.factorial_pos _
  have h₃ : (0 : ℝ) < (169*n).factorial := by exact_mod_cast Nat.factorial_pos _
  have hlog := Real.log_le_log (abs_pos.mpr h.1) h.2
  change _ ≤ Real.log (((168*n).factorial : ℝ)*(160*n).factorial*(169*n).factorial *
    (p⁻¹)^E * ((1-p⁻¹)⁻¹)^(320*n)) at hlog
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) h₃.ne',
    Real.log_mul h₁.ne' h₂.ne', Real.log_pow, Real.log_pow, Real.log_inv] at hlog
  push_cast at hlog
  have he : (1965199/3072000)*160^3*(n : ℝ)^3 ≤ E := unequalRealDecayExponent_ge n
  have hE := mul_le_mul_of_nonneg_right he (Real.log_nonneg hp.le)
  have hf₁ := log_factorial_le_sq (168*n)
  have hf₂ := log_factorial_le_sq (160*n)
  have hf₃ := log_factorial_le_sq (169*n)
  push_cast at hf₁ hf₂ hf₃
  linarith only [hlog, hE, hf₁, hf₂, hf₃]

/-- The real-axis estimate required by the exact irrationality criterion. -/
theorem unequalRealAxisEstimate : UnequalRealAxisEstimate := by
  intro p hp ε hε
  let L := Real.log ((1-p⁻¹)⁻¹)
  let A : ℝ := 168^2+160^2+169^2
  obtain ⟨M,hM⟩ := exists_nat_ge ((A+320*|L|)/ε)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (1 : ℕ)] with n hMn hn
  refine ⟨(unequal_abs_bounds hp n).1, ?_⟩
  change _ ≤ (-(1965199/3072000*160^3)*Real.log p+ε)*(n : ℝ)^3
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hMn' : (M : ℝ) ≤ n := by exact_mod_cast hMn
  have hBudget := (div_le_iff₀ hε).mp (hM.trans hMn')
  have hscale := mul_le_mul_of_nonneg_right hBudget (sq_nonneg (n : ℝ))
  have hnSq : (n : ℝ) ≤ (n : ℝ)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn')]
  have hL : 320*(n : ℝ)*L ≤ 320*|L| * (n : ℝ)^2 := calc
    _ ≤ 320*(n : ℝ)*|L| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ = 320*|L| * (n : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnSq (by positivity)
  have hd := log_unequalDeterminant_le hp n
  change _ ≤ -((1965199/3072000)*160^3*(n : ℝ)^3)*Real.log p +
    A*(n : ℝ)^2+320*n*L at hd
  linarith only [hd,hL,hscale]

end LambertGap.RootLocal
