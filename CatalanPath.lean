module

public import Mathlib
public import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic
import PathZeta

public section

namespace CurvePeriodReplay

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.CurvePeriods

/-- The odd terms of the difference of the two dilogarithms give the Catalan series. -/
theorem catalan_period :
    (∑' m : ℕ, (-1 : ℝ)^m / (2*(m : ℝ)+1)^2) ∈ PeriodReal := by
  let u : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hu : (u : ℂ) = Complex.I := rfl
  have hp : ‖(u : ℂ)‖ ≤ 1 := by simp [hu]
  have hn : ‖((-u : ℂˣ) : ℂ)‖ ≤ 1 := by simpa using hp
  have hi : Complex.I ∈ qbar := Complex.isIntegral_I ℚ
  have h₁ := pathLi_mem_periodField hp (by rw [hu]; exact hi) 1
  have h₂ := pathLi_mem_periodField hn (by rw [Units.val_neg, hu]; exact qbar.neg_mem hi) 1
  have h := ((hasSum_pathLi hp 1 (by decide)).sub
    (hasSum_pathLi hn 1 (by decide))).div_const (2 * Complex.I)
  have inj : Function.Injective (fun m : ℕ => 2 * m + 1) := by
    intro a b e
    dsimp at e
    omega
  have hs : HasSum (fun m : ℕ => (-1 : ℂ)^m / (2*m+1)^2)
      ((pathLi 1 u - pathLi 1 (-u)) / (2 * Complex.I)) := by
    rw [← inj.hasSum_iff] at h
    · convert h using 1
      ext m : 1
      simp only [Function.comp_apply, Units.val_neg, hu, pow_add, pow_mul, Complex.I_sq,
        neg_sq, pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [← sub_div, div_right_comm]
      congr 1
      · apply (eq_div_iff (by simp : (2 : ℂ) * Complex.I ≠ 0)).mpr
        ring
      · exact sq _
    · intro m hm
      have e : m = 2 * (m / 2) := by
        have : 2 * (m / 2) + 1 ≠ m := fun h => hm ⟨_,h⟩
        omega
      conv => lhs; rw [e]
      simp only [Units.val_neg, pow_mul, neg_sq, sub_self, zero_div]
  apply mem_periodReal.mpr
  rw [Complex.ofReal_tsum]
  push_cast
  rw [hs.tsum_eq]
  exact periodField.div_mem (periodField.sub_mem h₁ h₂)
    (periodField.mul_mem (by norm_num) (qbar_subset_periodField hi))

end CurvePeriodReplay
