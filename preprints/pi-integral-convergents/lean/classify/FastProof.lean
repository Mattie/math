module

public import classify.Fast

@[expose] public section

noncomputable section
namespace PiIntegral
open Polynomial Finset PiFractions
variable {a b : ℕ} {T L : ℤ[X]}

private theorem quotient_degree (hab : 0 < a + b) (hL : L.natDegree ≤ 1)
    (hT : (1 + X^2) * T = X^a * (1 - X)^b * L - C (2^b)) :
    T.natDegree < a + b := by
  by_cases hz : T = 0
  · simpa [hz] using hab
  have hd : (1 + X^2 : ℤ[X]).natDegree = 2 := by rw [natDegree_one_add, natDegree_X_pow]
  have hne : (1 + X^2 : ℤ[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    omega
  have hsub : (1 - X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
  have hb : ((1 - X : ℤ[X])^b).natDegree ≤ b := by
    rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left b hsub
  have h : ((1 + X^2) * T).natDegree ≤ a + b + 1 := by
    rw [hT]
    refine (natDegree_sub_le ..).trans (max_le ?_ (by simp))
    refine (natDegree_mul_le ..).trans (Nat.add_le_add ?_ hL)
    exact (natDegree_mul_le ..).trans (Nat.add_le_add (by rw [natDegree_X_pow]) hb)
  rw [natDegree_mul hne hz, hd] at h
  omega

private theorem eval_identity {R : Type*} [CommRing R] (hL : L.natDegree ≤ 1)
    (hT : (1 + X^2) * T = X^a * (1 - X)^b * L - C (2^b)) (x : R) :
    (1 + x^2) * aeval x T =
      x^a * (1 - x)^b * ((L.coeff 0 : R) + (L.coeff 1 : R) * x) - 2^b := by
  have he : aeval x L = (L.coeff 0 : R) + (L.coeff 1 : R) * x := by
    rw [aeval_eq_sum_range' (show L.natDegree < 2 by omega)]
    simp [sum_range_succ, zsmul_eq_mul]
  simpa [he, map_ofNat] using congrArg (aeval x : ℤ[X] →ₐ[ℤ] R) hT

-- Evaluate at i. Multiplicativity of normSq isolates the two integer coefficients.
private theorem norm_identity (hL : L.natDegree ≤ 1)
    (hT : (1 + X^2) * T = X^a * (1 - X)^b * L - C (2^b)) :
    (L.coeff 0 : ℝ)^2 + (L.coeff 1 : ℝ)^2 = 2^b := by
  open Complex in
  have he : I^a * (1 - I)^b * ((L.coeff 0 : ℂ) + (L.coeff 1 : ℂ) * I) = 2^b := by
    apply sub_eq_zero.mp
    rw [← eval_identity hL hT]
    simp [I_sq]
  have hn := congrArg Complex.normSq he
  have hI : Complex.normSq (1 - Complex.I) = 2 := by norm_num [Complex.normSq_apply]
  have h2 : Complex.normSq 2 = 2 * 2 := by norm_num [Complex.normSq_apply]
  have hlin : Complex.normSq ((L.coeff 0 : ℂ) + (L.coeff 1 : ℂ) * Complex.I) =
      (L.coeff 0 : ℝ)^2 + (L.coeff 1 : ℝ)^2 := by simp [Complex.normSq_apply, sq]
  rw [map_mul, map_mul, map_pow, map_pow, Complex.normSq_I, hI, hlin,
    one_pow, one_mul, map_pow, h2, mul_pow] at hn
  exact mul_left_cancel₀ (by positivity : (2 : ℝ)^b ≠ 0) hn

private theorem eval_as_sum {n : ℕ} (hd : T.natDegree < n) (x : ℝ) :
    aeval x T = ∑ k ∈ range n, (T.coeff k : ℝ) * x^k := by
  rw [aeval_eq_sum_range' hd]
  simp only [zsmul_eq_mul]

-- Use the full range from the integer degree bound, including any trailing zeros.
private theorem integral_eq_sum {n : ℕ} (hd : T.natDegree < n) :
    (∫ x in (0 : ℝ)..1, aeval x T) =
      ((∑ k ∈ range n, (T.coeff k : ℚ) / ((k : ℚ) + 1) : ℚ) : ℝ) := by
  simp_rw [eval_as_sum hd]
  rw [intervalIntegral.integral_finsetSum]
  · push_cast
    apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  · intro k _
    exact (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _

theorem lift_row (a b : ℕ) :
    (linearLift a b).coeff 0 = (row a b).u ∧ (linearLift a b).coeff 1 = -(row a b).v := by
  open Complex in
  have he : I^a * (1-I)^b * (((linearLift a b).coeff 0 : ℂ) +
      ((linearLift a b).coeff 1 : ℂ) * I) = 2^b := by
    apply sub_eq_zero.mp
    rw [← eval_identity (linearLift_degree a b) (smallQuotient_identity a b)]
    simp [I_sq]
  have h := (row_correct a b).1
  have hn := congrArg Complex.normSq h
  have hi : Complex.normSq (1 - Complex.I) = 2 := by norm_num [Complex.normSq_apply]
  have ht : ((row a b).u : ℝ)^2 + ((row a b).v : ℝ)^2 = 2^b := by
    rw [map_mul, map_pow, map_pow, Complex.normSq_I, hi, one_pow, one_mul] at hn
    simpa [Complex.normSq_apply, sq] using hn
  have ht' : ((row a b).u : ℂ)^2 + ((row a b).v : ℂ)^2 = 2^b := by exact_mod_cast ht
  have hj : Complex.I^a * (1-Complex.I)^b * (((row a b).u : ℂ) -
      ((row a b).v : ℂ) * Complex.I) = 2^b := by
    rw [← h]
    linear_combination ht' - ((row a b).v : ℂ)^2 * Complex.I_sq
  have hne : Complex.I^a * (1-Complex.I)^b ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hj
    exact (by norm_num : (2:ℂ)^b ≠ 0) hj.symm
  have hfull := mul_left_cancel₀ hne (he.trans hj.symm)
  have hr := congrArg Complex.re hfull
  have hh := congrArg Complex.im hfull
  simp at hr hh
  exact ⟨by exact_mod_cast hr, by exact_mod_cast hh⟩

theorem integral_scaled (a b : ℕ) (hab : 0 < a+b) :
    (coefficientIntegral (a+b) (smallQuotient a b).coeff : ℝ) =
      ((linearLift a b).coeff 0 : ℝ)*J a b +
      ((linearLift a b).coeff 1 : ℝ)*J (a+1) b - 2^b * J 0 0 := by
  have hL := linearLift_degree a b
  have hT := smallQuotient_identity a b
  have hd := quotient_degree hab hL hT
  have hk (i j : ℕ) : Continuous (kernel i j) := by
    unfold kernel
    exact (show Continuous (fun x : ℝ => x^i * (1-x)^j) by fun_prop).div
      (show Continuous (fun x : ℝ => 1+x^2) by fun_prop) (fun x => by dsimp; positivity)
  let u := ((linearLift a b).coeff 0 : ℝ)
  let v := ((linearLift a b).coeff 1 : ℝ)
  have h0 : Continuous (fun x => ((linearLift a b).coeff 0 : ℝ) * kernel a b x) := (continuous_const (y := u)).mul (hk a b)
  have h1 : Continuous (fun x => ((linearLift a b).coeff 1 : ℝ) * kernel (a+1) b x) := (continuous_const (y := v)).mul (hk (a+1) b)
  have h2 : Continuous (fun x => (2:ℝ)^b * kernel 0 0 x) := (continuous_const (y := (2:ℝ)^b)).mul (hk 0 0)
  have ha : Continuous (fun x => ((linearLift a b).coeff 0 : ℝ)*kernel a b x + ((linearLift a b).coeff 1 : ℝ)*kernel (a+1) b x) := h0.add h1
  unfold coefficientIntegral J
  rw [← integral_eq_sum hd, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h0.intervalIntegrable _ _) (h1.intervalIntegrable _ _),
    ← intervalIntegral.integral_sub (ha.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  congr 1
  funext x
  have hx := eval_identity hL hT x
  dsimp [kernel]
  rw [pow_succ]
  field_simp
  linear_combination hx

theorem fast_scaled (a b : ℕ) :
    ((compressedIntegral a b : ℚ) : ℝ) * (2^b * ((a+b).factorial : ℝ)) =
      (((row a b).u * (row a b).r - (row a b).v * (row a b).t : ℤ) : ℝ) := by
  by_cases hab : 0 < a+b
  · obtain ⟨hu,hv⟩ := lift_row a b
    have hn := norm_identity (linearLift_degree a b) (smallQuotient_identity a b)
    rw [hu, hv, Int.cast_neg, neg_sq] at hn
    have hi := integral_scaled a b hab
    rw [hu, hv, Int.cast_neg] at hi
    obtain ⟨-,hr,ht⟩ := row_correct a b
    unfold compressedIntegral
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, hi, Int.cast_sub, Int.cast_mul,
      Int.cast_mul, hr, ht, ← mul_assoc, div_mul_cancel₀ _ (by positivity), ← hn]
    ring
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a b
    simp [compressedIntegral, coefficientIntegral, row, axis]

theorem num_dvd_fastNum (a b : ℕ) :
    (compressedIntegral a b).num.natAbs ∣ fastNum a b := by
  let q := compressedIntegral a b
  let z := (row a b).u * (row a b).r - (row a b).v * (row a b).t
  have h : (q : ℝ) * (2^b * ((a+b).factorial : ℝ)) = (z : ℝ) := fast_scaled a b
  rw [Rat.cast_def, div_mul_eq_mul_div, div_eq_iff (by exact_mod_cast q.den_nz)] at h
  have h' : q.num * (2^b * ((a+b).factorial : ℤ)) = z * (q.den : ℤ) := by exact_mod_cast h
  have hd : q.num.natAbs ∣ z.natAbs * q.den := by
    rw [← Int.natAbs_natCast q.den, ← Int.natAbs_mul, ← h', Int.natAbs_mul]
    exact dvd_mul_right _ _
  exact q.reduced.dvd_of_dvd_mul_right hd

end PiIntegral
