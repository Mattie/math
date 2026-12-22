module

public import classify.initial.Base

@[expose] public section

noncomputable section
namespace PiFractions
open Polynomial Real

private theorem low (r z : ℚ) (h : below r z) :
    (r.den:ℝ)^2 * |π - (r:ℝ)| < z := by
  obtain ⟨h₁,h₂⟩ := h
  have ha := (Rat.cast_lt (K:=ℝ)).mpr h₁
  have hb := (Rat.cast_lt (K:=ℝ)).mpr h₂
  push_cast at ha hb
  rcases le_total (r:ℝ) π with hr | hr
  · rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_right (by linarith [pi_lt_d6] : π ≤ 3141593/1000000) _) (sq_nonneg _)) ha
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left (by linarith [pi_gt_d6] : (3141592:ℝ)/1000000 ≤ π) _) (sq_nonneg _)) hb

private theorem high (r z : ℚ) (h : above r z) :
    (z:ℝ) < (r.den:ℝ)^2 * |π - (r:ℝ)| := by
  rcases h with h | h
  · have ha := (Rat.cast_lt (K:=ℝ)).mpr h
    push_cast at ha
    exact ha.trans_le (mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (by linarith [pi_gt_d6] : (3141592:ℝ)/1000000 ≤ π) _).trans (le_abs_self _)) (sq_nonneg _))
  · have hb := (Rat.cast_lt (K:=ℝ)).mpr h
    push_cast at hb
    rw [abs_sub_comm]
    exact hb.trans_le (mul_le_mul_of_nonneg_left
      ((sub_le_sub_left (by linarith [pi_lt_d6] : π ≤ 3141593/1000000) _).trans (le_abs_self _)) (sq_nonneg _))

theorem initial_range {A b : ℕ} {S : ℤ[X]} {c : ℤ} (hL : A+2*b < 12)
    (eq : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    let r := fraction (A+2*b) S.coeff c
    ((r.den:ℝ)^2 * |π - (r:ℝ)| ≤ 1 ↔ InitialList A b r) ∧
    (if A = 4 ∧ b = 2 then (r.den:ℝ)^2 * |π - (r:ℝ)| < 1/10
      else 1/10 < (r.den:ℝ)^2 * |π - (r:ℝ)|) := by
  rw [fraction_eq_row eq]
  have hp := PiDyadicParity.parity_of_identity S c eq
  obtain ⟨h,h'⟩ := initial_checks ⟨A,by omega⟩ ⟨b,by omega⟩ hL hp
  dsimp only at h h' ⊢
  constructor
  · by_cases he : InitialList A b (rowFraction A b)
    · rw [ite_eq_left he] at h
      exact iff_of_true (by simpa using (low _ _ h).le) he
    · rw [ite_eq_right he] at h
      exact iff_of_false (not_le.mpr (by simpa using high _ _ h)) he
  · split_ifs at h' ⊢ with h
    · simpa using low _ _ h'
    · simpa using high _ _ h'

end PiFractions
