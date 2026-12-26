import BinaryST

/-! The integer point has height at most 2^((3K+1)M). The extra 1 ensures
a positive denominator for the choice of ε, even when K is zero. -/

namespace BinaryRank.Shift

variable {A B : Type}

/-- The integral point used at both places. -/
def point (f : A → B) (q : ℕ) (p : ℤ) (n : ℕ) (u : B → ℕ) : B ⊕ A → ℤ :=
  Sum.elim (fun j => (q:ℤ) * 2^n * 2^(u j)) (fun i => p * 2^(u (f i)))

theorem point_ne_zero [Nonempty B] (f : A → B) {q : ℕ} (p : ℤ) (n : ℕ)
    (u : B → ℕ) (hq : 1 ≤ q) : point f q p n u ≠ 0 := by
  intro h
  let j := Classical.arbitrary B
  have he : (q:ℤ) * 2^n * 2^(u j) = 0 := congrFun h (.inl j)
  have hpos : 0 < (q:ℤ) * 2^n * 2^(u j) := by positivity
  exact hpos.ne' he

theorem point_height [Fintype A] [Fintype B] (f : A → B)
    {K M q : ℕ} {p : ℤ} {n : ℕ} {u : B → ℕ}
    (hq : q ≤ 2^(K*M)) (hp : |p| ≤ (2:ℤ)^(K*M))
    (hn : n ≤ K*M) (hu : ∀ j, u j ≤ K*M) :
    ‖point f q p n u‖ ≤ (2:ℝ)^((3*K+1)*M) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  have hq' : (q:ℝ) ≤ (2:ℝ)^(K*M) := by exact_mod_cast hq
  have hp' : |(p:ℝ)| ≤ (2:ℝ)^(K*M) := by exact_mod_cast hp
  rintro (j | i)
  · simp only [point, Sum.elim_inl, Int.norm_eq_abs]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2:ℝ)^(K*M) * 2^n * 2^(u j) := by gcongr
      _ ≤ _ := by
        rw [← pow_add, ← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        have hj := hu j
        rw [add_mul, mul_assoc, one_mul]
        omega
  · simp only [point, Sum.elim_inr, Int.norm_eq_abs]
    push_cast
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2^(u (f i)) by positivity)]
    calc
      _ ≤ (2:ℝ)^(K*M) * 2^(u (f i)) := by gcongr
      _ ≤ _ := by
        rw [← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        have hi := hu (f i)
        rw [add_mul, mul_assoc, one_mul]
        omega

/-- Pass from the dyadic error budget to the Subspace Theorem threshold. -/
theorem threshold {K M : ℕ} {H T : ℝ} (hH : 0 < H) (hh : H ≤ (2:ℝ)^((3*K+1)*M))
    (ht : (2:ℝ)^M * T ≤ 1) : T ≤ H ^ (-((↑(3*K+1 : ℕ) : ℝ)⁻¹)) := by
  let C : ℕ := 3*K+1
  have hc : 0 < (C:ℝ) := by dsimp [C]; positivity
  rw [Real.rpow_neg hH.le]
  have hpow : H ^ ((C:ℝ)⁻¹) ≤ (2:ℝ)^M := by
    refine (Real.rpow_le_rpow hH.le hh (inv_nonneg.mpr hc.le)).trans_eq ?_
    change ((2:ℝ)^(C*M))^((C:ℝ)⁻¹) = _
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), Nat.cast_mul,
      mul_comm (C:ℝ), mul_assoc, mul_inv_cancel₀ hc.ne', mul_one, Real.rpow_natCast]
  refine le_trans ?_ ((inv_le_inv₀ (by positivity) (by positivity)).mpr hpow)
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
  exact ht

end BinaryRank.Shift
