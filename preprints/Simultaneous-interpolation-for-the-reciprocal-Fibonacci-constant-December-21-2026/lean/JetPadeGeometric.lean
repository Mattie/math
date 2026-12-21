module

public import JetPadeAlgebra
public import JetEval

@[expose] public section

open Polynomial
open scoped PowerSeries BigOperators

namespace Thin

variable {F : Type*} [NormedField F]

theorem jet_geometric_product (p q : F⟦X⟧) {R M N : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hp : ∀ n, ‖PowerSeries.coeff n p‖ ≤ M*(R/2)^n)
    (hq : ∀ n, ‖PowerSeries.coeff n q‖ ≤ N*R^n) (n : ℕ) :
    ‖PowerSeries.coeff n (p*q)‖ ≤ (2*M*N)*R^n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (norm_sum_le _ _).trans ?_
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖PowerSeries.coeff i p*PowerSeries.coeff (n-i) q‖ ≤ (M*N*R^n)*(1/2:ℝ)^i := by
    rw [norm_mul]
    refine (mul_le_mul (hp i) (hq (n-i)) (norm_nonneg _) (by positivity)).trans_eq ?_
    have his : i+(n-i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [show (R/2)^i = R^i*(1/2:ℝ)^i by rw [← mul_pow]; congr 1; ring]
    have he : R^i*R^(n-i) = R^n := by rw [← pow_add, his]
    calc
      _ = (M*N)*(R^i*R^(n-i))*(1/2:ℝ)^i := by ring
      _ = _ := by rw [he]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hsum := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)).sum_le_tsum
    (Finset.range (n+1)) (fun i _ => pow_nonneg (by norm_num : 0 ≤ (1:ℝ)/2) i)
  rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)] at hsum
  norm_num at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ M*N*R^n)).trans_eq (by ring)

theorem jet_geometric_rescale (q : F) (p : F⟦X⟧) {R M : ℝ} {D : ℕ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hq : ‖q‖ ≤ 1)
    (hp : ∀ n, ‖PowerSeries.coeff n p‖ ≤ M*R^n)
    (hD : ∀ n < D, PowerSeries.coeff n p = 0) (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.rescale q p)‖ ≤ (‖q‖^D*M)*R^n := by
  rw [PowerSeries.coeff_rescale, norm_mul, norm_pow]
  by_cases hn : n < D
  · rw [hD n hn, norm_zero, mul_zero]
    positivity
  · have hD' : D ≤ n := Nat.le_of_not_gt hn
    have hqpow := pow_le_pow_of_le_one (norm_nonneg q) hq hD'
    exact (mul_le_mul hqpow (hp n) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).trans_eq (by ring)

theorem jet_geometric_plus (p q : F⟦X⟧) {R M N : ℝ}
    (hp : ∀ n, ‖PowerSeries.coeff n p‖ ≤ M*R^n)
    (hq : ∀ n, ‖PowerSeries.coeff n q‖ ≤ N*R^n) (n : ℕ) :
    ‖PowerSeries.coeff n (p+q)‖ ≤ (M+N)*R^n := by
  rw [map_add, add_mul]
  exact (norm_add_le ..).trans (add_le_add (hp n) (hq n))

theorem jet_geometric_sub (p q : F⟦X⟧) {R M N : ℝ}
    (hp : ∀ n, ‖PowerSeries.coeff n p‖ ≤ M*R^n)
    (hq : ∀ n, ‖PowerSeries.coeff n q‖ ≤ N*R^n) (n : ℕ) :
    ‖PowerSeries.coeff n (p-q)‖ ≤ (M+N)*R^n := by
  rw [map_sub, add_mul]
  exact (norm_sub_le ..).trans (add_le_add (hp n) (hq n))

theorem jet_geometric_C_mul (u : F) (p : F⟦X⟧) {R M : ℝ}
    (hp : ∀ n, ‖PowerSeries.coeff n p‖ ≤ M*R^n) (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.C u*p)‖ ≤ (‖u‖*M)*R^n := by
  rw [PowerSeries.coeff_C_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp n) (norm_nonneg _)

theorem jet_geometric_polynomial (p : F[X]) {R : ℝ} (hR : 0 < R) :
    ∃ M ≥ 0, ∀ n, ‖PowerSeries.coeff n (p : F⟦X⟧)‖ ≤ M*R^n := by
  classical
  let M := ∑ j ∈ Finset.range (p.natDegree+1), ‖p.coeff j‖/R^j
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => by positivity
  refine ⟨M,hM,fun n => ?_⟩
  rw [Polynomial.coeff_coe]
  by_cases hd : n ≤ p.natDegree
  · apply (div_le_iff₀ (pow_pos hR n)).mp
    change ‖p.coeff n‖/R^n ≤ ∑ j ∈ Finset.range (p.natDegree+1), ‖p.coeff j‖/R^j
    refine Finset.single_le_sum (f := fun j => ‖p.coeff j‖/R^j) ?_ ?_
    · intro j _
      positivity
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hd)
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hd), norm_zero]
    positivity

end Thin
