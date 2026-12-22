module

public import classify.prime.Loss
public import classify.initial.Final
public import classify.corollary.Wallis
public import classify.Sound

@[expose] public section

noncomputable section
namespace Dalzell
open Polynomial Finset Real PiFractions

def score (r : ℚ) : ℝ := (r.den:ℝ)^2 * |π - (r:ℝ)|

def Mid : Prop :=
  ∀ {A b : ℕ} {S : ℤ[X]} {c : ℤ}, 12 ≤ A+2*b → A+2*b < 4000000 →
    X^A * (1-X)^(2*b) = (1+X^2)*S + C c →
    1 < score (fraction (A+2*b) S.coeff c)

theorem high (cert : Mid) {A b : ℕ} {S : ℤ[X]} {c : ℤ} (h : 12 ≤ A+2*b)
    (eq : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    1 < score (fraction (A+2*b) S.coeff c) := by
  by_cases hL : A+2*b < 4000000
  · exact cert h hL eq
  · exact lt_of_le_of_lt (Real.one_le_exp (by positivity)) (large_degree (by omega) eq)

theorem initial_values {A b : ℕ} {S : ℤ[X]} {c : ℤ}
    (eq : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    let r := fraction (A+2*b) S.coeff c
    (A=1 ∧ b=1 → r=3) ∧ (A=2 ∧ b=0 → r=4) ∧
    (A=3 ∧ b=1 → r=19/6) ∧ (A=4 ∧ b=2 → r=22/7) := by
  rw [fraction_eq_row eq]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> rintro ⟨rfl,rfl⟩ <;> decide +kernel

theorem reduced (cert : Mid) {A b : ℕ} {S : ℤ[X]} {c : ℤ}
    (eq : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    let r := fraction (A+2*b) S.coeff c
    (score r ≤ 1 ↔ InitialList A b r) ∧
    (PiConvs.Occurs r ↔ (A=1 ∧ b=1) ∨ (A=4 ∧ b=2)) ∧
    (A=4 ∧ b=2 → score r < 1/10) ∧
    (¬ (A=4 ∧ b=2) → 1/10 < score r) := by
  let r := fraction (A+2*b) S.coeff c
  have hlist : score r ≤ 1 ↔ InitialList A b r := by
    by_cases hl : A+2*b < 12
    · exact (initial_range hl eq).1
    · exact iff_of_false (high cert (by omega) eq).not_ge (by unfold InitialList; omega)
  refine ⟨hlist, ⟨?_,?_⟩, ?_, ?_⟩
  · intro h
    rcases hlist.mp (PiConvs.bound h).le with e | e | e | e
    · exact .inl ⟨e.1,e.2.1⟩
    · exact False.elim (PiConvs.not_four (e.2.2 ▸ (show PiConvs.Occurs r from h)))
    · exact False.elim (PiConvs.not_nineteen (e.2.2 ▸ (show PiConvs.Occurs r from h)))
    · exact .inr ⟨e.1,e.2.1⟩
  · intro h
    change PiConvs.Occurs r
    rcases h with h | h
    · rw [show r=3 from (initial_values eq).1 h]; exact PiConvs.three
    · rw [show r=22/7 from (initial_values eq).2.2.2 h]; exact PiConvs.twentyTwo
  · intro h
    simpa only [score, ite_eq_left h] using (initial_range (by omega) eq).2
  · intro h
    by_cases hl : A+2*b < 12
    · simpa only [score, ite_eq_right h] using (initial_range hl eq).2
    · exact lt_trans (by norm_num : (1:ℝ)/10 < 1) (high cert (by omega) eq)

theorem integral_value {A b : ℕ} {S : ℤ[X]} {c : ℤ}
    (eq : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    c ≠ 0 ∧ (fraction (A+2*b) S.coeff c : ℝ) =
      -4 * (∫ x in (0:ℝ)..1, aeval x S) / c ∧
    π - (fraction (A+2*b) S.coeff c : ℝ) =
      4 / (c:ℝ) * (∫ x in (0:ℝ)..1, kernel A (2*b) x) := by
  have hc := PiDyadicParity.constant_abs (R := ℝ) S c eq
  have hc' : (c:ℝ) ≠ 0 := abs_pos.mp (hc.symm ▸ (by positivity : (0:ℝ)<2^b))
  refine ⟨by exact_mod_cast hc', ?_⟩
  by_cases hl : 0 < A+2*b
  · have hd := degree_all A hl S c eq
    have he (x : ℝ) : aeval x S = ∑ k ∈ range (A+2*b), (S.coeff k : ℝ) * x^k := by
      rw [aeval_eq_sum_range' hd]
      simp only [zsmul_eq_mul]
    have ht : (∫ x in (0 : ℝ)..1, aeval x S) =
        ∑ k ∈ range (A+2*b), (S.coeff k : ℝ) / ((k : ℝ) + 1) := by
      simp_rw [he]
      rw [intervalIntegral.integral_finsetSum]
      · apply sum_congr rfl
        intro i _
        rw [intervalIntegral.integral_const_mul, integral_pow]
        simp [div_eq_mul_inv]
      · intro i _
        exact (continuous_const.mul (continuous_id.pow i)).intervalIntegrable _ _
    rw [ht, quotient_integral (show DividesOut A b S.coeff c from evaluate_all hl S c eq)]
    unfold fraction
    push_cast
    exact ⟨rfl, by field_simp; ring⟩
  · have ha : A = 0 := by omega
    have hb : b = 0 := by omega
    subst A b
    obtain ⟨hS,hc0⟩ := PiDyadicParity.quotient_unique (by decide : 0%2 = 0%2)
      (0 : ℤ[X]) 1 (by simp)
    obtain ⟨hS',hc1⟩ := PiDyadicParity.quotient_unique (by decide : 0%2 = 0%2) S c eq
    rw [hS', ← hS, hc1, ← hc0]
    simp [fraction, kernel, arctan_one]
    ring

end Dalzell
