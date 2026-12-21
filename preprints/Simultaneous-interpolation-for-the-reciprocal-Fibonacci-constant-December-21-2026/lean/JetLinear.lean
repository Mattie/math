module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped PowerSeries BigOperators

namespace Thin

variable {K : Type*} [Field K]

/-- Linear lift of the projective recursion. The entries store the
coefficients of the numerator and denominator, whose initial values
are zero and one respectively. -/
noncomputable def jetLift (q : K) (a b c : K⟦X⟧) (n : ℕ) : K × K :=
  Nat.strongRecOn n fun n prev =>
    if n = 0 then (0, 1)
    else
      let g := -(∑ i : Fin n, PowerSeries.coeff (n-i) c * q^(i : ℕ) *
        (prev i i.isLt).1) / (1 - q^n)
      let f := (∑ i : Fin n, PowerSeries.coeff (n-i) a * (prev i i.isLt).2) +
        ∑ i : Fin n, PowerSeries.coeff (n-i) b * q^(i : ℕ) * (prev i i.isLt).1
      (f, g)

@[simp] theorem jetLift_zero (q : K) (a b c : K⟦X⟧) :
    jetLift q a b c 0 = (0,1) := by rw [jetLift, Nat.strongRecOn_eq]; simp

theorem jetLift_step (q : K) (a b c : K⟦X⟧) {n : ℕ} (hn : n ≠ 0) :
    jetLift q a b c n =
      ((∑ i : Fin n, PowerSeries.coeff (n-i) a * (jetLift q a b c i).2) +
        (∑ i : Fin n, PowerSeries.coeff (n-i) b * q^(i : ℕ) * (jetLift q a b c i).1),
      -(∑ i : Fin n, PowerSeries.coeff (n-i) c * q^(i : ℕ) *
        (jetLift q a b c i).1) / (1-q^n)) := by
  conv_lhs => rw [jetLift, Nat.strongRecOn_eq]
  simp only [ite_eq_right hn, jetLift]

noncomputable def jetNumerator (q : K) (a b c : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk fun n => (jetLift q a b c n).1

noncomputable def jetDenominator (q : K) (a b c : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk fun n => (jetLift q a b c n).2

@[simp] theorem jetNumerator_const (q : K) (a b c : K⟦X⟧) :
    PowerSeries.constantCoeff (jetNumerator q a b c) = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, jetNumerator, PowerSeries.coeff_mk]

@[simp] theorem jetDenominator_const (q : K) (a b c : K⟦X⟧) :
    PowerSeries.constantCoeff (jetDenominator q a b c) = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, jetDenominator, PowerSeries.coeff_mk]

private theorem coeff_mul_fin_of_const_zero (a f : K⟦X⟧)
    (ha : PowerSeries.constantCoeff a = 0) (n : ℕ) :
    PowerSeries.coeff n (a*f) =
      ∑ i : Fin n, PowerSeries.coeff (n-i) a * PowerSeries.coeff i f := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, ha,
    mul_zero, add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => PowerSeries.coeff (n-j) a * PowerSeries.coeff j f)]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem jetNumerator_eq (q : K) (a b c : K⟦X⟧)
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    jetNumerator q a b c =
      a * jetDenominator q a b c + b * PowerSeries.rescale q (jetNumerator q a b c) := by
  apply PowerSeries.ext
  intro n
  rw [map_add, coeff_mul_fin_of_const_zero _ _ ha, coeff_mul_fin_of_const_zero _ _ hb]
  by_cases hn : n = 0
  · subst n
    simp [jetNumerator, PowerSeries.coeff_mk]
  · simp only [jetNumerator, jetDenominator, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
    rw [jetLift_step q a b c hn]
    simp only [mul_assoc]

theorem jetDenominator_eq (q : K) (a b c : K⟦X⟧)
    (hq : ∀ n : ℕ, 0 < n → q^n ≠ 1) (hc : PowerSeries.constantCoeff c = 0) :
    jetDenominator q a b c =
      PowerSeries.rescale q (jetDenominator q a b c) -
        c * PowerSeries.rescale q (jetNumerator q a b c) := by
  apply PowerSeries.ext
  intro n
  rw [map_sub, coeff_mul_fin_of_const_zero _ _ hc]
  by_cases hn : n = 0
  · subst n
    simp [jetDenominator, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
  · simp only [jetNumerator, jetDenominator, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
    let S := ∑ i : Fin n, PowerSeries.coeff (n-i) c * q^(i : ℕ) * (jetLift q a b c i).1
    have hg : (jetLift q a b c n).2 = -S / (1-q^n) :=
      congrArg Prod.snd (jetLift_step q a b c hn)
    simp only [← mul_assoc]
    change (jetLift q a b c n).2 = q^n * (jetLift q a b c n).2 - S
    rw [hg]
    field_simp [sub_ne_zero.mpr (hq n (Nat.pos_of_ne_zero hn)).symm]
    ring

end Thin
