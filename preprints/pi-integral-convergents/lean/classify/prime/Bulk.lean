module

public import classify.prime.Interval
public import classify.Effective

@[expose] public section

noncomputable section
namespace PiFractions
open Polynomial Finset Real

private lemma log_rate : log (1891/1000) ≤ 0.638 := by
  have h := log_le_log (show (0:ℝ) < (1891/1000)^25 by positivity)
    (show (1891/1000:ℝ)^25 ≤ 2^23 by norm_num)
  rw [log_pow, log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [Real.log_two_lt_d9]

private lemma log_small {x y : ℝ} (hx : 4000000 ≤ x) (hy : 0 < y) (h : y ≤ 4*x) :
    log y ≤ 0.001*x := by
  have hy' := log_le_log hy h
  rw [log_mul (by norm_num) (by linarith), show (4:ℝ) = 2^2 by norm_num, log_pow] at hy'
  norm_num only [Nat.cast_ofNat] at hy'
  linarith [PiPrime.log_cost hx, Real.log_two_lt_d9]

theorem exp_of_bulk {L : ℕ} {Q P : ℝ} (hL : 4000000 ≤ L) (hQ : 0 < Q)
    (hq : 0.964 * L ≤ log Q)
    (h : 2 * Q^2 ≤ P * (4*(L:ℝ))^2 * ((L:ℝ)+1) * (1891/1000:ℝ)^(3*L)) :
    exp ((L:ℝ)/100) < P := by
  have hx : (4000000:ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0:ℝ) < L := by linarith
  by_contra! he
  have h' : 2 * Q^2 ≤ exp ((L:ℝ)/100) * (4*(L:ℝ))^2 * ((L:ℝ)+1) *
      (1891/1000:ℝ)^(3*L) := by
    exact h.trans (by gcongr)
  have hl := log_le_log (by positivity) h'
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_pow, log_pow, log_pow, Nat.cast_mul] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith [log_small hx (show 0 < 4*(L:ℝ) by positivity) le_rfl,
    log_small hx (show 0 < (L:ℝ)+1 by positivity) (by linarith),
    mul_le_mul_of_nonneg_left log_rate hpos.le, Real.log_two_gt_d9]

theorem exp_lower {A b : ℕ} {S : ℤ[X]} {c : ℤ} (hL : 4000000 ≤ A+2*b)
    (eq : X^A*(1-X)^(2*b) = (1+X^2)*S + C c)
    (hgood : ∃ s : Finset ℕ, (∀ p ∈ s, Good A b p) ∧
      Chebyshev.theta ((A+2*b:ℕ):ℝ) - Chebyshev.theta (((A+2*b:ℕ):ℝ)/65) ≤
        Real.log ((∏ p ∈ s, p : ℕ):ℝ) + 12000) :
    let r := fraction (A+2*b) S.coeff c
    exp (((A+2*b:ℕ):ℝ)/100) < (r.den:ℝ)^2 * |π - (r:ℝ)| := by
  obtain ⟨s, hs, hq⟩ := hgood
  have hQ : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hs p hp).1.pos
  have hx : (4000000:ℝ) ≤ ((A+2*b:ℕ):ℝ) := by exact_mod_cast hL
  exact exp_of_bulk hL (Nat.cast_pos.mpr hQ) (by linarith [PiPrime.theta_interval hx])
    (bulk_bound (by omega) eq s hs)

end PiFractions
