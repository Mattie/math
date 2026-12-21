module

public import FibonacciBound.Rates

@[expose] public section

/- Pass from the finite rational kernel to a quantitative real linear form. -/
set_option autoImplicit false
open Finset
open scoped goldenRatio
noncomputable section
namespace MeasureScout

/-- φ raised to a real exponent. -/
def phiExp (x : ℝ) := Real.exp (x * Real.log φ)

theorem phiExp_mono : Monotone phiExp := fun _ _ h =>
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Real.log_pos Real.one_lt_goldenRatio).le)

private theorem geom_phi {x : ℝ} (t : ℕ) :
    phiExp (x-t) = phiExp x * (φ⁻¹)^t := by
  unfold phiExp
  rw [sub_mul, Real.exp_sub, Real.exp_natCast_mul, Real.exp_log Real.goldenRatio_pos,
      inv_pow, div_eq_mul_inv]

private theorem phiExp_lg {x : ℚ} (hx : 0 < x) : phiExp (lg x) = (x:ℝ) := by
  unfold phiExp lg
  rw [div_mul_cancel₀ _ (Real.log_pos Real.one_lt_goldenRatio).ne',Real.exp_log]
  exact_mod_cast hx

private theorem geom_lower : 0 ≤ φ⁻¹ := (inv_pos.mpr Real.goldenRatio_pos).le
private theorem geom_upper : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

def reciprocal (i : ℕ) : ℝ := 1 / (F i : ℝ)
def xi : ℝ := ∑' i, reciprocal i

theorem reciprocal_summable : Summable reciprocal := by
  apply Summable.of_nonneg_of_le _ _
    ((summable_geometric_of_lt_one geom_lower geom_upper).mul_left (phiExp 2))
  · intro i
    unfold reciprocal F
    push_cast
    positivity
  · intro i
    change 1 / (F i : ℝ) ≤ phiExp 2 * φ⁻¹^i
    rcases Nat.eq_zero_or_pos i with hi|hi
    · simp only [hi, F,Nat.fib_zero,Nat.cast_zero,Rat.cast_zero,div_zero,pow_zero,mul_one]
      exact (Real.exp_pos _).le
    have hh : lg (1 / F i) ≤ 2 - (i:ℝ) := by
      rw [lg_div one_ne_zero (Fpos hi).ne', show lg 1 = 0 by simp [lg]]
      linarith [(lg_F hi).1]
    have h := phiExp_mono hh
    rw [phiExp_lg (one_div_pos.mpr (Fpos hi)), geom_phi, Rat.cast_div, Rat.cast_one] at h
    exact h

def coeff (n : ℕ) : ℚ := ∑ k ∈ range (7*n+1), weight n k

def finitePart (n : ℕ) : ℚ :=
   ∑ k ∈ range (7*n+1), weight n k * (∑ j ∈ Ioc 0 (8*n-k), 1 / F j)

/-- Shift the full infinite sum starting at 8n+1, then discard the proved zero block. -/
theorem form_sum {n : ℕ} (hn : 4 ∣ n) :
    HasSum (fun t : ℕ => (kernel n (14*n+1+t) : ℝ)) ((coeff n:ℝ) * xi - finitePart n) := by
  let u (m : ℕ) := (kernel n (8*n+1+m) : ℝ)
  have hf : HasSum u ((coeff n:ℝ)*xi - finitePart n) := by
    let f (k t : ℕ) := (weight n k : ℝ) * reciprocal (t+(8*n-k+1))
    let g (k : ℕ) := (weight n k : ℝ) * (xi - ∑ j ∈ range (8*n-k+1), reciprocal j)
    have hs (k : ℕ) (_ : k ∈ range (7*n+1)) : HasSum (f k) (g k) :=
      ((hasSum_nat_add_iff' _).mpr reciprocal_summable.hasSum).mul_left (weight n k : ℝ)
    have hu : u = fun t => ∑ k ∈ range (7*n+1), f k t := by
      funext t
      unfold u kernel
      rw [Rat.cast_sum]
      apply sum_congr rfl
      intro k hk
      have := mem_range.mp hk
      rw [Rat.cast_div, show 8*n+1+t-k=t+(8*n-k+1) by omega]
      simp only [f, reciprocal, mul_one_div]
    have hv : (coeff n:ℝ)*xi - finitePart n = ∑ k ∈ range (7*n+1), g k := by
      unfold coeff finitePart
      rw [Rat.cast_sum, Rat.cast_sum, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      have hI : range (8*n-k+1) = insert 0 (Ioc 0 (8*n-k)) := by
        ext j
        simp only [mem_range,mem_insert,mem_Ioc]
        omega
      have hz : reciprocal 0 = 0 := by simp [reciprocal,F]
      rw [Rat.cast_mul, Rat.cast_sum]
      unfold g
      rw [hI, sum_insert (by simp), hz, zero_add, mul_sub]
      simp only [reciprocal, Rat.cast_div, Rat.cast_one]
    rw [hu,hv]
    exact hasSum_sum hs
  have hzero : ∑ i ∈ range (6*n), u i = 0 := by
    refine sum_eq_zero ?_
    intro i hi
    have := mem_range.mp hi
    unfold u kernel
    rw [weight_zeros (by omega) (by omega) (by omega), Rat.cast_zero]
  have ht := (hasSum_nat_add_iff' (6*n)).mpr hf
  rw [hzero,sub_zero] at ht
  suffices (fun t => (kernel n (14*n+1+t) : ℝ)) = (fun t => u (t+6*n)) by
    rw [this]
    exact ht
  funext t
  unfold u
  rw [show 8*n+1+(t+6*n)=14*n+1+t by omega]


theorem raw_remainder {n : ℕ} (hn : 4 ∣ n) :
    phiExp (-49*(n:ℝ)^2 - 27*n) ≤ (coeff n:ℝ)*xi - finitePart n ∧
    (coeff n:ℝ)*xi - finitePart n ≤ phiExp (-49*(n:ℝ)^2 - n + 3) := by
  let x := -49*(n:ℝ)^2 - n + 1
  let f (t : ℕ) := (kernel n (14*n+1+t) : ℝ)
  have hs : HasSum f ((coeff n:ℝ)*xi - finitePart n) := form_sum hn
  have hp (t : ℕ) : 0 < kernel n (14*n+1+t) := weight_positive hn (by omega)
  have hl := phiExp_mono (lg_kernel hn 0).1
  rw [phiExp_lg (hp _), Nat.cast_zero, mul_zero, sub_zero] at hl
  refine ⟨hl.trans ?_, ?_⟩
  · rw [← hs.tsum_eq]
    exact hs.summable.le_tsum 0 (fun i _ => by unfold f; exact_mod_cast (hp i).le)
  · have ht (t : ℕ) : f t ≤ phiExp x * φ⁻¹^t := by
      have hi : lg (kernel n (14*n+1+t)) ≤ x-t := by
        apply (lg_kernel hn t).2.trans
        unfold x
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) t)]
      have hh := phiExp_mono hi
      rw [phiExp_lg (hp t), geom_phi] at hh
      exact hh
    have hu := hs.summable.tsum_le_tsum ht
      ((summable_geometric_of_lt_one geom_lower geom_upper).mul_left (phiExp x))
    rw [hs.tsum_eq,(summable_geometric_of_lt_one geom_lower geom_upper).tsum_mul_left,
        tsum_geometric_of_lt_one geom_lower geom_upper] at hu
    have he : (1-φ⁻¹)⁻¹ = φ^2 := by
      have h := Real.goldenRatio_ne_zero
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [mul_sub, mul_one, show φ^2 * φ⁻¹ = φ by field_simp, Real.goldenRatio_sq]
      ring
    have hx : phiExp (x+2) = phiExp x * φ^2 := by
      unfold phiExp
      rw [add_mul, Real.exp_add, two_mul, Real.exp_add, Real.exp_log Real.goldenRatio_pos, pow_two]
    rw [he, ← hx] at hu
    convert hu using 2
    unfold x
    ring

theorem raw_coefficient (n : ℕ) :
    |(coeff n:ℝ)| ≤ (7*n+1:ℝ) * phiExp (193/4*(n:ℝ)^2 + 21*n) := by
  unfold coeff
  rw [Rat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (k : ℕ) (hk : k ∈ range (7*n+1)) :
      |(weight n k:ℝ)| ≤ phiExp (193/4*(n:ℝ)^2 + 21*n) := by
    rcases eq_or_ne (weight n k) 0 with h|h
    · rw [h, Rat.cast_zero, abs_zero]
      exact (Real.exp_pos _).le
    have hi := lg_weight (Nat.le_of_lt_succ (mem_range.mp hk))
    rw [← lg_abs] at hi
    have hb := phiExp_mono hi
    rw [phiExp_lg (abs_pos.mpr h), Rat.cast_abs] at hb
    exact hb
  apply (Finset.sum_le_sum h).trans
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl


/-- Integer linear forms with explicit positive errors before taking the lcm limit.
    Specializing n to 4r gives one pair for every r. -/
theorem integer_forms {n : ℕ} (hn : 4 ∣ n) :
    let M : ℝ := clearDen n
    0 < M ∧ ∃ A B : ℤ,
      |(A:ℝ)| ≤ M * ((7*n+1:ℝ) * phiExp (193/4*(n:ℝ)^2 + 21*n)) ∧
      M * phiExp (-49*(n:ℝ)^2 - 27*n) ≤ A * xi - B ∧
      A * xi - B ≤ M * phiExp (-49*(n:ℝ)^2 - n + 3) := by
  obtain ⟨A,B,hA,hB⟩ := both_integer n
  have ha : (clearDen n : ℝ) * (coeff n : ℝ) = A := by
    rw [← Rat.cast_mul]
    unfold coeff
    exact_mod_cast hA
  have hb : (clearDen n : ℝ) * (finitePart n : ℝ) = B := by
    rw [← Rat.cast_mul]
    unfold finitePart
    exact_mod_cast hB
  have hp : 0 < (clearDen n : ℝ) := by
    have h : 0 < clearDen n :=
      div_pos (by exact_mod_cast pre_pos (u := Nat.fib) (fun _ hi => Nat.fib_pos.mpr hi) (8*n))
        (by exact_mod_cast gain_pos n)
    exact_mod_cast h
  refine ⟨hp,A,B,?_,?_⟩
  · rw [← ha, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (raw_coefficient n) hp.le
  · rw [← ha, ← hb, mul_assoc, ← mul_sub]
    exact ⟨mul_le_mul_of_nonneg_left (raw_remainder hn).1 hp.le,
           mul_le_mul_of_nonneg_left (raw_remainder hn).2 hp.le⟩

end MeasureScout
