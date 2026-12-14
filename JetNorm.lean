module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Shift
public import Mathlib.RingTheory.Polynomial.GaussNorm

@[expose] public section

/-! Polynomial Gauss norm estimates. Basic lemmas adapted from SharpRolle.GaussDisk. -/

namespace Multiplicity

open Polynomial

variable {K : Type*} [NormedField K] {R : ℝ} {f : K[X]}

/-- The Gauss norm with weights `R ^ i` on the coefficients. -/
noncomputable def gn (R : ℝ) (f : K[X]) : ℝ :=
  f.gaussNorm (NormedField.toAbsoluteValue K) R

theorem gn_zero (K : Type*) [NormedField K] (R : ℝ) : gn R (0 : K[X]) = 0 :=
  gaussNorm_zero (NormedField.toAbsoluteValue K) R

theorem gn_C (R : ℝ) (a : K) : gn R (C a) = ‖a‖ :=
  gaussNorm_C (NormedField.toAbsoluteValue K) R a

theorem gn_neg (R : ℝ) (f : K[X]) : gn R (-f) = gn R f := by
  simp only [gn, gaussNorm, support_neg, coeff_neg, AbsoluteValue.map_neg]

theorem gn_nonneg (hR : 0 < R) (f : K[X]) : 0 ≤ gn R f :=
  f.gaussNorm_nonneg (NormedField.toAbsoluteValue K) hR.le

theorem gn_pos (hR : 0 < R) (hf : f ≠ 0) : 0 < gn R f := by
  refine (gn_nonneg hR f).lt_of_ne (Ne.symm ?_)
  exact mt (f.gaussNorm_eq_zero_iff (NormedField.toAbsoluteValue K)
    (fun _ h => norm_eq_zero.mp h) hR).mp hf

theorem gn_coeff_zero_le (hR : 0 < R) (f : K[X]) : ‖f.coeff 0‖ ≤ gn R f := by
  have h := f.le_gaussNorm (NormedField.toAbsoluteValue K) hR.le 0
  rw [pow_zero, mul_one] at h
  exact h

variable [IsUltrametricDist K]

theorem gn_mul (hR : 0 < R) (f g : K[X]) : gn R (f * g) = gn R f * gn R g :=
  gaussNorm_mul (v := NormedField.toAbsoluteValue K)
    IsUltrametricDist.isNonarchimedean_norm hR f g

theorem gn_add_le (hR : 0 < R) (f g : K[X]) :
    gn R (f + g) ≤ max (gn R f) (gn R g) :=
  isNonarchimedean_gaussNorm (NormedField.toAbsoluteValue K)
    IsUltrametricDist.isNonarchimedean_norm hR.le f g


theorem gn_one (K : Type*) [NormedField K] (r : ℝ) : gn r (1 : K[X]) = 1 := by
  simpa using gn_C r (1 : K)

theorem gn_pow (hr : 0 < R) (g : K[X]) (i : ℕ) : gn R (g^i) = (gn R g)^i := by
  induction i with
  | zero => simp [gn_one]
  | succ i ih => rw [pow_succ, gn_mul hr, ih, pow_succ]

theorem gn_hasse (hr : 0 < R) (f : K[X]) (k : ℕ) :
    gn R (hasseDeriv k f) * R ^ k ≤ gn R f := by
  obtain ⟨i, hi⟩ := (hasseDeriv k f).exists_eq_gaussNorm (NormedField.toAbsoluteValue K) R
  change gn R (hasseDeriv k f) = ‖(hasseDeriv k f).coeff i‖ * R ^ i at hi
  rw [hi, hasseDeriv_coeff, norm_mul, mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _))
    (pow_nonneg hr.le _)).trans (f.le_gaussNorm (NormedField.toAbsoluteValue K) hr.le (i+k))

variable {s : ℝ}

theorem gn_sum_weight {ι : Type*} (hr : 0 < R) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (t : Finset ι) (u : ι → K[X]) (h : ∀ i ∈ t, gn R (u i) * a ≤ b) :
    gn R (∑ i ∈ t, u i) * a ≤ b := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa [gn_zero] using hb
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    refine (mul_le_mul_of_nonneg_right (gn_add_le hr _ _) ha).trans ?_
    rw [max_mul_of_nonneg _ _ ha]
    exact max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

noncomputable def jw (R s : ℝ) (F : PowerSeries K[X]) (i : ℕ) :=
  gn R (PowerSeries.coeff i F) * s^i

theorem jw_prod (hr : 0 < R) (hs : 0 < s) (F H : PowerSeries K[X]) (n : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∀ i ≤ n, jw R s F i ≤ a) (hH : ∀ i ≤ n, jw R s H i ≤ b) :
    jw R s (F*H) n ≤ a*b := by
  rw [jw, PowerSeries.coeff_mul]
  apply gn_sum_weight hr (pow_nonneg hs.le _) (mul_nonneg ha hb)
  rintro ⟨i,j⟩ hij
  change gn R (PowerSeries.coeff i F * PowerSeries.coeff j H) * s ^ n ≤ _
  have he : i+j = n := Finset.mem_antidiagonal.mp hij
  rw [gn_mul hr, ← he, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hF i (by omega)) (hH j (by omega))
    (mul_nonneg (gn_nonneg hr _) (pow_nonneg hs.le _)) ha

theorem jw_inv (hr : 0 < R) (hs : 0 < s) (F : PowerSeries K[X])
    (hF : ∀ i, jw R s F i ≤ 1) (n : ℕ) :
    jw R s (PowerSeries.invOfUnit F 1) n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [jw, PowerSeries.coeff_invOfUnit]
    split
    · subst n; simp [gn_one]
    · simp only [inv_one, Units.val_one, neg_one_mul, gn_neg]
      apply gn_sum_weight hr (pow_nonneg hs.le _) zero_le_one
      rintro ⟨i,j⟩ hij
      have he : i+j = n := Finset.mem_antidiagonal.mp hij
      simp only
      split
      · rename_i hj
        rw [gn_mul hr, ← he, pow_add, mul_mul_mul_comm]
        exact (mul_le_mul (hF i) (ih j hj)
          (mul_nonneg (gn_nonneg hr _) (pow_nonneg hs.le _)) zero_le_one).trans (by simp)
      · simp [gn_zero]

theorem jw_jet (hr : 0 < R) {g : K[X]} (he : gn R g * s = R) (f : K[X]) (i : ℕ) :
    jw R s (jet g f) i ≤ gn R f := by
  rw [jw, jet_coeff, gn_mul hr, gn_pow hr, mul_comm ((gn R g)^i), mul_assoc, ← mul_pow, he]
  exact gn_hasse hr _ _

theorem jw_unit (hr : 0 < R) {g : K[X]} (hg : g ≠ 0) (he : gn R g * s = R) (i : ℕ) :
    jw R s (unitJet g) i ≤ 1 := by
  have h := jw_jet hr he g i
  rw [jet_self, jw, PowerSeries.coeff_C_mul, gn_mul hr, mul_assoc] at h
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact h) (gn_pos hr hg)

theorem jw_deriv (hr : 0 < R) (hs : 0 < s) {g : K[X]} (hg : g ≠ 0)
    (he : gn R g * s = R) (h : K[X]) (n : ℕ) :
    jw R s (PowerSeries.derivative (quotientJet g h)) n ≤ gn R (pairW g h) := by
  let G := unitJet g
  let I := PowerSeries.invOfUnit G 1
  have hI : ∀ i, jw R s I i ≤ 1 := jw_inv hr hs G (jw_unit hr hg he)
  have hGI : G * I = 1 := PowerSeries.mul_invOfUnit G 1 (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, unitJet_zero]; rfl)
  have e : PowerSeries.derivative (quotientJet g h) = I * (I * jet g (pairW g h)) := by
    rw [quotient_deriv hg]
    change _ = I * (I * (G ^ 2 * _))
    rw [← mul_assoc, ← mul_assoc, ← sq, ← mul_pow, mul_comm I G, hGI, one_pow, one_mul]
  rw [e]
  have hb := gn_nonneg hr (pairW g h)
  have f (a : PowerSeries K[X]) (ha : ∀ i, jw R s a i ≤ gn R (pairW g h)) (m : ℕ) :
      jw R s (I * a) m ≤ gn R (pairW g h) := by
    simpa only [one_mul] using jw_prod hr hs I a m zero_le_one hb
      (fun i _ => hI i) (fun i _ => ha i)
  exact f _ (f _ (jw_jet hr he _)) n

end Multiplicity
