module

public import DegreeAnchor
public import DegreeArithmetic
public import DegreeRemainder
public import FieldBlock
public import Ball
public import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section

/-! # Composing a residue annihilator with a homogeneous lift -/

namespace Expo.Degree

open Polynomial Weighted Ball

section Algebra

variable {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} {π : R}

lemma digits_power (hp : p.Prime) (k : ℕ) : (Nat.digits p (p ^ k)).sum = 1 := by
  induction k with
  | zero => simp [Nat.digits_of_lt p 1 Nat.one_ne_zero hp.one_lt]
  | succ k ih => rw [pow_succ,digit_sum_mul_base hp,ih]

lemma good_comp (hp : p.Prime) (hdiv : π ^ (p-1) ∣ (p : R)) {F P : R[X]}
    (hF : good p π 1 F) (hP : good p π 1 P) : good p π 1 (F.comp P) := by
  rw [comp_eq_sum_left, sum_def]
  refine Finset.sum_induction _ (good p π 1) (fun _ _ => good_add) good_zero ?_
  intro j _
  rw [mul_comm]
  by_cases hj : (Nat.digits p j).sum = 0
  · have h : j = 0 := by
      have hnil : Capacity.blocks p j = [] :=
        List.length_eq_zero_iff.mp (by rw [Capacity.length_blocks,hj])
      have hs := Capacity.sum_blocks hp.two_le j
      simpa [hnil] using hs.symm
    subst j
    simpa using good_C p π 1 (F.coeff 0)
  have h := FieldBlock.good_pow_digits hp hdiv hP j
  have he : (Nat.digits p j).sum = 1 + ((Nat.digits p j).sum - 1) := by omega
  rw [he] at h
  have hd := hF j
  rw [he,pow_add] at hd
  by_cases hz : π = 0
  · intro i
    by_cases hi : (Nat.digits p i).sum = 0
    · simp [hi]
    simp [hz,zero_pow hi]
  exact good_mul_C_of_dvd h ((mul_dvd_mul_iff_left (pow_ne_zero 1 hz)).mp hd)

omit [IsDomain R] in
lemma pulls_back (P : R[X]) (xs : List R) :
    P * product xs ∣ (product (0 :: xs.map (fun x => P.eval x))).comp P := by
  have h : product xs ∣ (product (xs.map (fun x => P.eval x))).comp P := by
    induction xs with
    | nil => simp [product]
    | cons x xs ih =>
      have he (y : R) (ys : List R) : product (y::ys) = (X-C y) * product ys := rfl
      rw [List.map_cons,he,he,mul_comp,sub_comp,X_comp,C_comp]
      exact mul_dvd_mul X_sub_C_dvd_sub_C_eval ih
  have he (ys : List R) : product (0::ys) = X * product ys := by simp [product]
  rw [he,mul_comp,X_comp]
  exact mul_dvd_mul (dvd_refl _) h

end Algebra

section Size

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {p a : ℕ} {π u : integers K}

private lemma common {c : ℝ} {e : ℕ} (hc : 0 ≤ c) (he : 0 < e)
    (ys : List (integers K)) (hy : ∀ y ∈ ys, ‖(y : K)‖ ^ e ≤ c) :
    ∃ u : integers K, (∀ y ∈ ys, u ∣ y) ∧ ‖(u : K)‖ ^ e ≤ c := by
  classical
  by_cases h0 : ∀ y ∈ ys, y = 0
  · exact ⟨0,fun y h => by rw [h0 y h], by simpa [zero_pow he.ne']⟩
  push Not at h0
  obtain ⟨y,hy',hne⟩ := h0
  obtain ⟨u, hu, h⟩ := Finset.exists_max_image ys.toFinset (fun v => ‖(v : K)‖)
    ⟨y, List.mem_toFinset.mpr hy'⟩
  have hne' : (y : K) ≠ 0 := fun he => hne (Subtype.ext he)
  have hu0 := (norm_pos_iff.mpr hne').trans_le (h y (List.mem_toFinset.mpr hy'))
  exact ⟨u, fun z hz => (dvd_iff (norm_pos_iff.mp hu0)).mpr
    (h z (List.mem_toFinset.mpr hz)), hy _ (List.mem_toFinset.mp hu)⟩

private lemma power_divides
    (hπ : 0 < ‖(π : K)‖) (hl : ‖(π : K)‖ < 1) {e j D : ℕ} (he : 0 < e)
    (hu : ‖(u : K)‖ ^ e ≤ ‖(π : K)‖ ^ (p-1))
    (hj : e * ((Nat.digits p j).sum - 1) ≤ (p-1) * (D-j)) :
    π ^ (Nat.digits p j).sum ∣ π ^ 1 * u ^ (D-j) := by
  have dv : π ^ ((Nat.digits p j).sum - 1) ∣ u ^ (D-j) := by
    apply (dvd_iff (by simpa using (pow_ne_zero ((Nat.digits p j).sum - 1)
      (norm_pos_iff.mp hπ)))).mpr
    simp only [Subring.coe_pow,norm_pow]
    apply le_of_pow_le_pow_left₀ he.ne' (by positivity)
    calc
      _ = (‖(u : K)‖ ^ e) ^ (D-j) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (‖(π : K)‖ ^ (p-1)) ^ (D-j) := pow_le_pow_left₀ (by positivity) hu _
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm _ e]
        exact pow_le_pow_of_le_one hπ.le hl.le hj
  refine dvd_trans (pow_dvd_pow π (show (Nat.digits p j).sum ≤ 1 +
    ((Nat.digits p j).sum - 1) by omega)) ?_
  rw [pow_add]
  exact mul_dvd_mul_left _ dv

lemma compress (hp : p.Prime) (ha : (if p = 2 then 1 else 0) < a)
    (hπ : 0 < ‖(π : K)‖) (hl : ‖(π : K)‖ < 1)
    (ys : List (integers K)) (hs : ys.length ≤ a + 2)
    (hy : ∀ y ∈ ys, ‖(y : K)‖ ^ (a - (if p = 2 then 1 else 0)) ≤ ‖(π : K)‖ ^ (p-1)) :
    ∃ F : Polynomial (integers K), F.Monic ∧ F.natDegree = p ^ a ∧
      product ys ∣ F ∧ good p π 1 F := by
  obtain ⟨hD,hsmall⟩ := arithmetic hp ha
  obtain ⟨u,hdiv,hu⟩ := common (by positivity) (Nat.sub_pos_of_lt ha) ys hy
  obtain ⟨F,hm,hn,hf,hcoeff⟩ := small_remainder ys hdiv (hs.trans hD)
  refine ⟨F,hm,hn,hf,?_⟩
  intro j
  rcases lt_trichotomy j (p ^ a) with hj | rfl | hj
  · obtain ⟨hc,hz⟩ := hcoeff j hj
    by_cases hjs : ys.length ≤ j
    · simp [hz hjs]
    exact (power_divides hπ hl (Nat.sub_pos_of_lt ha) hu
      (hsmall j (by omega))).trans (mul_dvd_mul_left _ hc)
  · rw [digits_power hp]
    exact dvd_mul_right _ _
  · simp [coeff_eq_zero_of_natDegree_lt (hn.trans_lt hj)]

end Size
end Expo.Degree
