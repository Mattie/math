module

public import JetProductCore
public import JetCutoff

@[expose] public section

namespace Thin

variable {F E : Type*} [NormedField F] [NormedAddCommGroup E] [NormedSpace F E]

theorem jetIterate_append (T : ℕ → E →ₗ[F] E) (i k m : ℕ) (u : E) :
    jetIterate T i (k+m) u = jetIterate T (i+k) m (jetIterate T i k u) := by
  induction k generalizing i u with
  | zero => simp [jetIterate]
  | succ k ih =>
    rw [Nat.succ_add]
    change jetIterate T (i+1) (k+m) (T i u) =
      jetIterate T (i+(k+1)) m (jetIterate T (i+1) k (T i u))
    rw [ih, show i+1+k = i+(k+1) by omega]

theorem jetIterate_extend_bound (T : ℕ → E →ₗ[F] E) (u : E) {M B : ℝ}
    {i k h m : ℕ} (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hkh : k ≤ h) (hh : h ≤ k+m)
    (hT : ∀ j, i+k ≤ j → j < i+h → ∀ v, ‖T j v‖ ≤ M*‖v‖)
    (hPre : ‖jetIterate T i k u‖ ≤ B) : ‖jetIterate T i h u‖ ≤ M^m*B := by
  let T' (j : ℕ) : E →ₗ[F] E := if i+k ≤ j ∧ j < i+h then T j else 0
  have hT' (j : ℕ) (v : E) : ‖T' j v‖ ≤ M*‖v‖ := by
    by_cases hj : i+k ≤ j ∧ j < i+h
    · simpa only [T', ite_eq_left hj] using hT j hj.1 hj.2 v
    · simp only [T', ite_eq_right hj, LinearMap.zero_apply, norm_zero]
      exact mul_nonneg (zero_le_one.trans hM) (norm_nonneg _)
  let l := h-k
  have heq : h = k+l := (Nat.add_sub_of_le hkh).symm
  have hl : l ≤ m := by dsimp [l]; omega
  have hEq : jetIterate T' (i+k) l = jetIterate T (i+k) l :=
    jetIterate_congr_steps (fun j hj hj' => by
      have hjl : j < i+h := by omega
      simp only [T', ite_eq_left (And.intro hj hjl)])
  nth_rw 1 [heq]
  rw [jetIterate_append, ← hEq]
  calc
    _ ≤ M^l * ‖jetIterate T i k u‖ := jetIterate_norm T' M (zero_le_one.trans hM) hT' _ _ _
    _ ≤ M^l * B := mul_le_mul_of_nonneg_left hPre (pow_nonneg (zero_le_one.trans hM) _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hl) hB

/-- The number of factors after stopping at log radius S is uniformly
bounded when the overall height differs by a bounded amount from s/2. -/
theorem jet_suffix_length {s S C : ℝ} {h : ℕ} (hs : S ≤ s)
    (hh : (h : ℝ) ≤ s/2+C) :
    ((h : ℝ)-(jetStop s S : ℝ)) < S/2+C+1 := by
  have hStop := (jetStop_bounds hs).2
  linarith

end Thin
