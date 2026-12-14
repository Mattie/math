module

public import Mathlib
import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic
import OAI.NumberTheory.Transcendence.Exponential.ME.Spec

public section

namespace CurvePeriodReplay

open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.CurvePeriods

private theorem log_trans {x : ℝ} (hx : 0 < x) (ha : IsAlgebraic ℚ x) (hne : x ≠ 1)
    (li : LinearIndependent qbar (fun z : qbar => Complex.exp z)) :
    Transcendental ℚ (Real.log x) := by
  intro h
  let z : qbar := ⟨Real.log x, mem_algebraicClosure_iff.mpr
    (h.algHom (algebraMap ℝ ℂ).toRatAlgHom)⟩
  let a : qbar := ⟨x, mem_algebraicClosure_iff.mpr
    (ha.algHom (algebraMap ℝ ℂ).toRatAlgHom)⟩
  have he : z = 0 := li.eq_of_smul_apply_eq_smul_apply 1 a z 0 one_ne_zero (by
    rw [one_smul]
    change Complex.exp (Real.log x) = (x : ℂ) * Complex.exp 0
    rw [← Complex.ofReal_exp, Real.exp_log hx, Complex.exp_zero, mul_one])
  have hz : (Real.log x : ℂ) = 0 := congrArg Subtype.val he
  have hl : Real.log x = 0 := by exact_mod_cast hz
  exact hne (by rw [← Real.exp_log hx, hl, Real.exp_zero])

private theorem even_data (F : IntermediateField ℚ ℝ) (hp : Real.pi ∈ F)
    (ht : Transcendental ℚ Real.pi) (k : ℕ) (hk : k ≠ 0) :
    (riemannZeta (2 * k)).re ∈ F ∧ Irrational (riemannZeta (2 * k)).re := by
  let r : ℚ := (-1) ^ (k + 1) * 2 ^ (2 * k - 1) * bernoulli (2 * k) / (2 * k).factorial
  have he : riemannZeta (2 * k) = ((Real.pi ^ (2 * k) * (r : ℝ) : ℝ) : ℂ) := by
    rw [riemannZeta_two_mul_nat hk]
    dsimp [r]
    push_cast
    ring
  have hr : r ≠ 0 := by
    intro h
    apply riemannZeta_ne_zero_of_one_lt_re (s := 2 * k) (by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
        Complex.natCast_im, mul_zero, sub_zero]
      exact_mod_cast (show 1 < 2 * k by omega))
    simp [he, h]
  rw [he, Complex.ofReal_re]
  exact ⟨mul_mem (pow_mem hp _) (F.algebraMap_mem r),
    irrational_mul_ratCast_iff.mpr ⟨hr, (ht.pow (by omega)).irrational⟩⟩

theorem log_exponent {x : ℝ} (hx : 0 < x) (ha : IsAlgebraic ℚ x) (hne : x ≠ 1) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      Real.log x ≠ m / q ∧ |Real.log x - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  have hm : Real.log x ∈ PeriodReal := by
    apply mem_periodReal.mpr
    apply Curves.log_mem_periodField
    rw [← Complex.ofReal_exp, Real.exp_log hx]
    exact mem_algebraicClosure_iff.mpr (ha.algHom (algebraMap ℝ ℂ).toRatAlgHom)
  exact real_curve_period_approximation.irrational _ hm
    (log_trans hx ha hne Exponential.ME.LindemannWeierstrass.assembled).irrational

theorem zeta_even_exponent (k : ℕ) (hk : k ≠ 0) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      (riemannZeta (2 * k)).re ≠ m / q ∧ |(riemannZeta (2 * k)).re - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  obtain ⟨hm, hi⟩ := even_data PeriodReal Approx.PiPeriod.assembled
    Approx.PiTranscendental.assembled k hk
  exact real_curve_period_approximation.irrational _ hm hi

private theorem pi_zpow_data (F : IntermediateField ℚ ℝ) (hp : Real.pi ∈ F)
    (ht : Transcendental ℚ Real.pi) (n : ℤ) (hn : n ≠ 0) :
    Real.pi ^ n ∈ F ∧ Irrational (Real.pi ^ n) := by
  cases n with
  | ofNat k =>
    have hk : 0 < k := Nat.pos_of_ne_zero (fun e => hn (by subst k; rfl))
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact ⟨pow_mem hp k, (ht.pow hk).irrational⟩
  | negSucc k =>
    rw [zpow_negSucc]
    exact ⟨inv_mem (pow_mem hp _), (ht.pow (Nat.succ_pos k)).irrational.inv⟩

private theorem affine_irrational {a b t : ℝ} (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0)
    (hb : IsAlgebraic ℚ b) (ht : Transcendental ℚ t) : Irrational (a * t + b) := by
  by_contra h
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  have he : t = (q - b) / a := by
    rw [eq_div_iff ha0, mul_comm, ← hq, add_sub_cancel_right]
  apply ht
  rw [he, ← mem_algebraicClosure_iff]
  exact div_mem (sub_mem ((algebraicClosure ℚ ℝ).algebraMap_mem q)
    (mem_algebraicClosure_iff.mpr hb)) (mem_algebraicClosure_iff.mpr ha)

theorem pi_zpow_exponent (n : ℤ) (hn : n ≠ 0) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      Real.pi ^ n ≠ m / q ∧ |Real.pi ^ n - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  obtain ⟨hm, hi⟩ := pi_zpow_data PeriodReal Approx.PiPeriod.assembled
    Approx.PiTranscendental.assembled n hn
  exact real_curve_period_approximation.irrational _ hm hi

private theorem alg_mem {a : ℝ} (ha : IsAlgebraic ℚ a) : a ∈ PeriodReal :=
  mem_periodReal.mpr (Curves.qbar_subset_periodField (mem_algebraicClosure_iff.mpr
    (ha.algHom (algebraMap ℝ ℂ).toRatAlgHom)))

theorem affine_log_exponent {x a b : ℝ} (hx : 0 < x) (ha : IsAlgebraic ℚ x) (hne : x ≠ 1)
    (hc : IsAlgebraic ℚ a) (hc0 : a ≠ 0) (hb : IsAlgebraic ℚ b) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      a * Real.log x + b ≠ m / q ∧ |a * Real.log x + b - m / q| < q ^ (-w)), (w : EReal)) = 2 := by
  have hm : Real.log x ∈ PeriodReal := by
    apply mem_periodReal.mpr
    apply Curves.log_mem_periodField
    rw [← Complex.ofReal_exp, Real.exp_log hx]
    exact mem_algebraicClosure_iff.mpr (ha.algHom (algebraMap ℝ ℂ).toRatAlgHom)
  exact real_curve_period_approximation.irrational _
    (add_mem (mul_mem (alg_mem hc) hm) (alg_mem hb))
    (affine_irrational hc hc0 hb (log_trans hx ha hne Exponential.ME.LindemannWeierstrass.assembled))

#print axioms pi_zpow_exponent
#print axioms affine_log_exponent

#print axioms log_exponent
#print axioms zeta_even_exponent

end CurvePeriodReplay
