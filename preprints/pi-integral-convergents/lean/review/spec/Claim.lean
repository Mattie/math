module

public import Reassessment

@[expose] public section

open Polynomial
namespace SpecCheck

theorem admissible (A B : ℕ) :
    (∃ (S : ℤ[X]) (c : ℤ), X^A * (1-X)^B = (1+X^2) * S + C c) ↔
      (4 : ℤ) ∣ 2 * (A : ℤ) - (B : ℤ) := by
  rw [PiDyadicParity.constant_remainder_iff]
  omega

-- The family reaches both extremes, even with one exponent held fixed.
example (n : ℕ) : ∃ (S : ℤ[X]) (c : ℤ),
    X^(2*n+1) * (1-X)^2 = (1+X^2) * S + C c := by
  rw [admissible]
  omega

example (n : ℕ) : ∃ (S : ℤ[X]) (c : ℤ),
    X^1 * (1-X)^(4*n+2) = (1+X^2) * S + C c := by
  rw [admissible]
  omega

-- Nat subtraction before testing divisibility would incorrectly include (1,3).
example : ¬ ∃ (S : ℤ[X]) (c : ℤ), X^1 * (1-X)^3 = (1+X^2) * S + C c := by
  rw [admissible]
  decide

private theorem integral (S : ℤ[X]) (L : ℕ) (h : S.natDegree < L) :
    (∫ x in (0 : ℝ)..1, aeval x S) =
      ∑ k ∈ Finset.range L, (S.coeff k : ℝ) / ((k : ℝ) + 1) := by
  have he (x : ℝ) : aeval x S = ∑ k ∈ Finset.range L, (S.coeff k : ℝ) * x^k := by
    rw [aeval_eq_sum_range' h]
    simp only [zsmul_eq_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  · intro i _
    exact (continuous_const.mul (continuous_id.pow i)).intervalIntegrable _ _

theorem claim :
    ∃ N : ℕ, ∀ A B : ℕ, 1 ≤ B → N ≤ A+B →
      (4 : ℤ) ∣ 2 * (A : ℤ) - (B : ℤ) →
      ∃ (S : ℤ[X]) (c p : ℤ) (q : ℕ),
        X^A * (1-X)^B = (1+X^2) * S + C c ∧
        (∀ (T : ℤ[X]) (d : ℤ), X^A * (1-X)^B = (1+X^2) * T + C d → T = S ∧ d = c) ∧
        c ≠ 0 ∧ 0 < q ∧ p.natAbs.Coprime q ∧
        (p : ℝ) / q = -4 * (∫ x in (0 : ℝ)..1, aeval x S) / c ∧
        Real.exp (((A : ℝ) + B) / 12) ≤ (q : ℝ)^2 * |Real.pi - (p : ℝ) / q| := by
  obtain ⟨N, hN⟩ := PiFractions.exponential_obstruction
  refine ⟨N, ?_⟩
  intro A B hB hbig hcong
  obtain ⟨he, hp⟩ := (PiDyadicParity.constant_remainder_iff A B).mp ((admissible A B).mpr hcong)
  have hB' : 2*(B/2) = B := by omega
  let S := PiDyadicParity.quotient A (B/2)
  let c := PiDyadicParity.residue A (B/2)
  have hS : X^A * (1-X)^B = (1+X^2) * S + C c := by
    have eq := PiDyadicParity.quotient_identity hp
    rwa [hB'] at eq
  have hu (T : ℤ[X]) (d : ℤ) (ht : X^A * (1-X)^B = (1+X^2) * T + C d) :
      T = S ∧ d = c := PiDyadicParity.quotient_unique hp T d (by rwa [hB'])
  have hc : c ≠ 0 := by
    apply Int.natAbs_ne_zero.mp
    rw [PiDyadicParity.residue_abs]
    positivity
  have hd : S.natDegree < A+B := by
    have h := PiDyadicParity.polynomial_degree A (show 0 < B/2 by omega) S
      (PiDyadicParity.quotient_identity hp)
    rwa [hB'] at h
  let r := PiFractions.fraction (A+B) S.coeff c
  have hr : (r.num : ℝ) / r.den = (r : ℝ) := (Rat.cast_def r).symm
  refine ⟨S, c, r.num, r.den, hS, hu, hc, r.den_pos, r.reduced, ?_, ?_⟩
  · rw [hr, integral S _ hd]
    unfold r PiFractions.fraction
    push_cast
    rfl
  · rw [hr, ← Nat.cast_add]
    exact hN A B S c hbig hB hS

end SpecCheck
