module

public import Reassessment

@[expose] public section

noncomputable section
namespace PiFractions
open Polynomial Finset Real

private theorem D_degree : (1 + (X : ℤ[X])^2).natDegree = 2 := by
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt,
    Polynomial.natDegree_X_pow]
  simp

private theorem D_nonzero : (1 + (X : ℤ[X])^2) ≠ 0 := by
  intro h
  have he := D_degree
  rw [h, Polynomial.natDegree_zero] at he
  omega

theorem degree_all (A : ℕ) {b : ℕ} (hb : 0 < A+2*b) (S : ℤ[X]) (c : ℤ)
    (hS : X^(A) * (1-X)^(2*b) = (1+X^2)*S + C c) :
    S.natDegree < A+2*b := by
  by_cases hs : S = 0
  · rw [hs, Polynomial.natDegree_zero]
    omega
  have h₁ : ((1-X) : ℤ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have h₂ : ((1-X : ℤ[X])^(2*b)).natDegree ≤ 2*b :=
    (Polynomial.natDegree_pow_le_of_le (2*b) h₁).trans (by simp)
  have h₃ : (X^(A)*(1-X : ℤ[X])^(2*b)).natDegree ≤ A+2*b :=
    Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_pow _).le h₂
  have h₄ := Polynomial.natDegree_sub_le_of_le h₃
    (Polynomial.natDegree_C c).le
  rw [hS, add_sub_cancel_right, Polynomial.natDegree_mul D_nonzero hs, D_degree] at h₄
  omega

theorem evaluate_all {R : Type*} [CommRing R] {A b : ℕ} (hb : 0 < A+2*b)
    (S : ℤ[X]) (c : ℤ) (hS : X^A * (1-X)^(2*b) = (1+X^2)*S + C c) :
    ∀ x : R, x^A * (1-x)^(2*b) =
      (1+x^2) * (∑ k ∈ range (A+2*b), (S.coeff k : R) * x^k) + (c : R) := by
  have hd := degree_all A hb S c hS
  intro x
  have h := congrArg (eval₂RingHom (Int.castRingHom R) x) hS
  rw [map_mul, map_pow, map_pow, map_sub, map_one, map_add, map_mul,
    map_add, map_one, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C] at h
  rw [eval₂_eq_sum, Polynomial.sum_over_range' S (by simp) (A+2*b) hd] at h
  exact h

def Good (A b : ℕ) (p : ℕ) : Prop :=
  Nat.Prime p ∧ 2 < p ∧ p ≤ A+2*b ∧ A+2*b < p*p ∧
  (A%p + (2*b)%p < p → ¬(p:ℤ) ∣ (PiIntegral.compressedIntegral (A/p) (2*b/p)).num)

variable {A b : ℕ} {S : ℤ[X]} {c : ℤ}

theorem good_dvd (eq : X^A*(1-X)^(2*b) = (1+X^2)*S + C c)
    {p : ℕ} (hp : Good A b p) :
    p ∣ (A+2*b).choose (2*b) * (fraction (A+2*b) S.coeff c).den := by
  obtain ⟨prime, h2, -, hs, hu⟩ := hp
  let _ : Fact p.Prime := ⟨prime⟩
  by_cases hn : A%p + (2*b)%p < p
  · have hc : ¬ (p : ℤ) ∣ c := by
      rintro ⟨k,h⟩
      have ha := (PiDyadicParity.quotient_unique (PiDyadicParity.parity_of_identity S c eq)
        S c eq).2
      have hd : p ∣ c.natAbs := ⟨k.natAbs, by rw [h, Int.natAbs_mul, Int.natAbs_natCast]⟩
      rw [ha, PiDyadicParity.residue_abs] at hd
      exact h2.not_ge (Nat.le_of_dvd (by decide) (prime.dvd_of_dvd_pow hd))
    exact dvd_mul_of_dvd_right ((PiIntegral.denominator_iff
      (prime.odd_of_ne_two (by omega)) hn hs hc
      (S := S) (by rw [eq, add_sub_cancel_right])).mpr (hu hn)) _
  · exact dvd_mul_of_dvd_left (PiBudget.carry_dvd prime (le_of_not_gt hn)) _

theorem collect_good (hL : 0 < A+2*b)
    (eq : X^A*(1-X)^(2*b) = (1+X^2)*S + C c)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Good A b p) :
    2^b * ∏ p ∈ s, p ≤ 4 * (A+2*b) * (A+2*b).choose (2*b) *
      (fraction (A+2*b) S.coeff c).den := by
  let L := A+2*b
  let h := b-2-Nat.log 2 b
  let q := (fraction (A+2*b) S.coeff c).den
  have hq : 0 < q := Rat.den_pos _
  have h₂ : 2^h ∣ q := by
    by_cases hb : 0 < b
    · exact PiDyadicParity.power_dvd_denominator (PiDyadicParity.parity_of_identity S c eq) hb S c eq
    · simp [h, show b = 0 by omega]
  obtain ⟨r, hr⟩ := h₂
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun he => by simp [he] at hr; omega
  have hc : 0 < L.choose (2*b) := Nat.choose_pos (by dsimp [L]; omega)
  have hpr : (∏ p ∈ s, p) ∣ L.choose (2*b) * r := by
    apply Finset.prod_primes_dvd _ (fun p hm => (hs p hm).1.prime)
    intro p hm
    have hp := hs p hm
    have hd : p ∣ L.choose (2*b) * q := good_dvd eq hp
    rw [hr, mul_left_comm] at hd
    exact (hp.1.dvd_mul.mp hd).resolve_left fun he =>
      hp.2.1.not_ge (Nat.le_of_dvd (by decide) (hp.1.dvd_of_dvd_pow he))
  have ht := Nat.le_of_dvd (mul_pos hc hr0) hpr
  have hpow : 2^b ≤ 4 * L * 2^h := by
    by_cases hb : 0 < b
    · calc
        2^b ≤ 2^(2 + Nat.log 2 b + h) := by
          apply Nat.pow_le_pow_right (by decide)
          dsimp [h]
          omega
        _ = 4 * 2^(Nat.log 2 b) * 2^h := by rw [pow_add, pow_add]; norm_num
        _ ≤ 4 * L * 2^h := by
          have hh := (Nat.pow_log_le_self 2 hb.ne').trans (show b ≤ L by dsimp [L]; omega)
          gcongr
    · have h' : 0 < L := hL
      simp [h, show b = 0 by omega]
      omega
  change 2^b * (∏ p ∈ s, p) ≤ 4 * L * L.choose (2*b) * q
  rw [hr]
  exact (Nat.mul_le_mul hpow ht).trans_eq (by ring)

theorem bulk_bound (hL : 0 < A+2*b)
    (eq : X^A*(1-X)^(2*b) = (1+X^2)*S + C c)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Good A b p) :
    let r := fraction (A+2*b) S.coeff c
    2*((∏ p ∈ s, p : ℕ) : ℝ)^2 ≤
      ((r.den : ℝ)^2 * |π - (r : ℝ)|) * (4*((A+2*b:ℕ) : ℝ))^2 *
        (((A+2*b:ℕ) : ℝ)+1) * (1891/1000:ℝ)^(3*(A+2*b)) := by
  let L := A+2*b
  let r := fraction L S.coeff c
  let q := (r.den : ℝ)
  let D := (L.choose (2*b) : ℝ)
  let Q : ℝ := (∏ p ∈ s, p : ℕ)
  have h := collect_good hL eq s hs
  have hq : (2:ℝ)^b * Q ≤ 4 * L * D * q := by
    dsimp [Q, q, r, D, L]
    exact_mod_cast h
  have hq' : Q ≤ 4 * L * (q * D / 2^b) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have he := product_budget (A := A) (b := b) (s := S.coeff) (c := c)
    (evaluate_all hL S c eq) (PiDyadicParity.constant_abs S c eq)
    (show (0:ℝ) < 891/1000 by norm_num) (by norm_num)
  simp only [show (1:ℝ)+891/1000 = 1891/1000 by norm_num, ← pow_mul] at he
  calc
    _ ≤ 2 * (4 * (L:ℝ) * (q*D / 2^b))^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq' 2) (by norm_num)
    _ = (4*(L:ℝ))^2 * (2 * (q*D/2^b)^2) := by ring
    _ ≤ (4*(L:ℝ))^2 * (q^2 * |π - (r : ℝ)| * ((L:ℝ)+1) *
       (1891/1000:ℝ)^(3*L)) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by dsimp [q, r, L]; ring

end PiFractions
