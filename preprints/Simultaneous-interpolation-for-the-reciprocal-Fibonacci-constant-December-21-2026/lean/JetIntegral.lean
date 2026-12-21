module

public import JetTrunc
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Polynomial
open scoped PowerSeries BigOperators

namespace Thin

variable {K : Type*} [Field K]

private theorem coeff_mul_split (p q : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (p*q) = PowerSeries.constantCoeff p * PowerSeries.coeff n q +
      ∑ i : Fin n, PowerSeries.coeff (n-(i : ℕ)) p * PowerSeries.coeff i q := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, add_comm,
    mul_comm (PowerSeries.coeff n q), Fin.sum_univ_eq_sum_range
      (fun i : ℕ => PowerSeries.coeff (n-i) p*PowerSeries.coeff i q)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem projective_series_coeff_mem (S : Subring K)
    {q : K} (hq : q ∈ S) {a b c d w : K⟦X⟧}
    (ha0 : PowerSeries.constantCoeff a = 0) (hb0 : PowerSeries.constantCoeff b = 0)
    (hd0 : PowerSeries.constantCoeff d = 1)
    (hA : ∀ n, PowerSeries.coeff n a ∈ S) (hB : ∀ n, PowerSeries.coeff n b ∈ S)
    (hC : ∀ n, PowerSeries.coeff n c ∈ S) (hD : ∀ n, PowerSeries.coeff n d ∈ S)
    (hw0 : PowerSeries.constantCoeff w = 0)
    (hw : c+d*w-(a+b*w)*PowerSeries.rescale q w = 0) :
    ∀ n, PowerSeries.coeff n w ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0]
      exact S.zero_mem
    · let z := PowerSeries.rescale q w
      have hz (i : ℕ) (hi : i < n) : PowerSeries.coeff i z ∈ S := by
        change PowerSeries.coeff i (PowerSeries.rescale q w) ∈ S
        rw [PowerSeries.coeff_rescale]
        exact S.mul_mem (S.pow_mem hq i) (ih i hi)
      have hwz (i : ℕ) (hi : i < n) : PowerSeries.coeff i (w*z) ∈ S := by
        rw [PowerSeries.coeff_mul]
        apply S.sum_mem
        intro k hk
        have hk' := Finset.mem_antidiagonal.mp hk
        exact S.mul_mem (ih k.1 (by omega)) (hz k.2 (by omega))
      have hr : c+d*w-(a*z+b*(w*z)) = 0 := by
        simp only [z]
        rw [← mul_assoc, ← add_mul]
        exact hw
      have h := congrArg (PowerSeries.coeff n) hr
      simp only [map_add, map_sub, map_zero] at h
      rw [coeff_mul_split d w, coeff_mul_split a z, coeff_mul_split b (w*z),
        ha0, hb0, hd0, zero_mul, zero_add, one_mul] at h
      have hsD : (∑ i : Fin n, PowerSeries.coeff (n-(i : ℕ)) d*PowerSeries.coeff i w) ∈ S :=
        S.sum_mem fun i _ => S.mul_mem (hD _) (ih i i.isLt)
      have hsA : (∑ i : Fin n, PowerSeries.coeff (n-(i : ℕ)) a*PowerSeries.coeff i z) ∈ S :=
        S.sum_mem fun i _ => S.mul_mem (hA _) (hz i i.isLt)
      have hsB : (∑ i : Fin n, PowerSeries.coeff (n-(i : ℕ)) b*PowerSeries.coeff i (w*z)) ∈ S :=
        S.sum_mem fun i _ => S.mul_mem (hB _) (hwz i i.isLt)
      have hh : PowerSeries.coeff n w =
          (∑ i : Fin n, PowerSeries.coeff (n-(i : ℕ)) a*PowerSeries.coeff i z) +
          (∑ i : Fin n, PowerSeries.coeff (n-(i : ℕ)) b*PowerSeries.coeff i (w*z)) -
          PowerSeries.coeff n c -
          ∑ i : Fin n, PowerSeries.coeff (n-(i : ℕ)) d*PowerSeries.coeff i w := by
        linear_combination h
      rw [hh]
      exact S.sub_mem (S.sub_mem (S.add_mem hsA hsB) (hC n)) hsD

/-- Scaling the argument by D clears the denominators of the entire
formal projective slope when D times the inverse bottom-right constant
is integral. The growth is a fixed exponential denominator, independent
of the depth of the truncation. -/
theorem projective_series_denominator (S : Subring K)
    {D q : K} (hD : D ∈ S) (hq : q ∈ S) {a b c d w : K⟦X⟧}
    (ha0 : PowerSeries.constantCoeff a = 0) (hb0 : PowerSeries.constantCoeff b = 0)
    (hc0 : PowerSeries.constantCoeff c = 0)
    (hd0 : PowerSeries.constantCoeff d ≠ 0)
    (hDen : D*(PowerSeries.constantCoeff d)⁻¹ ∈ S)
    (hA : ∀ n, PowerSeries.coeff n a ∈ S) (hB : ∀ n, PowerSeries.coeff n b ∈ S)
    (hC : ∀ n, PowerSeries.coeff n c ∈ S) (hD' : ∀ n, PowerSeries.coeff n d ∈ S)
    (hw0 : PowerSeries.constantCoeff w = 0)
    (hw : c+d*w-(a+b*w)*PowerSeries.rescale q w = 0) :
    ∀ n, D^n * PowerSeries.coeff n w ∈ S := by
  let e := (PowerSeries.constantCoeff d)⁻¹
  let ρ := PowerSeries.rescale D
  let t (p : K⟦X⟧) := ρ p * PowerSeries.C e
  let W := ρ w
  have ht (p : K⟦X⟧) (hp : PowerSeries.constantCoeff p*e ∈ S)
      (hc : ∀ n, PowerSeries.coeff n p ∈ S) (n : ℕ) : PowerSeries.coeff n (t p) ∈ S := by
    change PowerSeries.coeff n (PowerSeries.rescale D p * PowerSeries.C e) ∈ S
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_rescale]
    cases n with
    | zero =>
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, pow_zero, one_mul] using hp
    | succ n =>
      rw [pow_succ, show D^n*D*PowerSeries.coeff (n+1) p*e =
        (D*e)*(D^n*PowerSeries.coeff (n+1) p) by ring]
      exact S.mul_mem hDen (S.mul_mem (S.pow_mem hD _) (hc _))
  have hconst (p : K⟦X⟧) : PowerSeries.constantCoeff (t p) = PowerSeries.constantCoeff p*e := by
    simp only [t, ρ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_rescale, pow_zero, one_mul]
  have ha' : PowerSeries.constantCoeff (t a) = 0 := by rw [hconst, ha0, zero_mul]
  have hb' : PowerSeries.constantCoeff (t b) = 0 := by rw [hconst, hb0, zero_mul]
  have hd' : PowerSeries.constantCoeff (t d) = 1 := by rw [hconst]; exact mul_inv_cancel₀ hd0
  have hw' : PowerSeries.constantCoeff W = 0 := by
    simpa only [W, ρ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul] using hw0
  have hcomm : ρ (PowerSeries.rescale q w) = PowerSeries.rescale q W := by
    apply PowerSeries.ext
    intro i
    simp only [ρ, W, PowerSeries.coeff_rescale]
    ring
  have hres := congrArg ρ hw
  simp only [map_add, map_sub, map_mul, map_zero, hcomm] at hres
  have heq : t c+t d*W-(t a+t b*W)*PowerSeries.rescale q W = 0 := by
    simp only [t, W]
    linear_combination PowerSeries.C e*hres
  have htd : PowerSeries.constantCoeff d*e ∈ S := by
    change PowerSeries.constantCoeff d*(PowerSeries.constantCoeff d)⁻¹ ∈ S
    rw [mul_inv_cancel₀ hd0]
    exact S.one_mem
  have hmem := projective_series_coeff_mem S hq ha' hb' hd'
    (ht a (by rw [ha0, zero_mul]; exact S.zero_mem) hA)
    (ht b (by rw [hb0, zero_mul]; exact S.zero_mem) hB)
    (ht c (by rw [hc0, zero_mul]; exact S.zero_mem) hC)
    (ht d htd hD')
    hw' heq
  intro n
  simpa only [W, ρ, PowerSeries.coeff_rescale] using hmem n

end Thin
