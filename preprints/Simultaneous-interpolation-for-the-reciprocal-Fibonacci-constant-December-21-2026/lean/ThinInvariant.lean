module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Thin

/-- A uniform lower bound on the scalar norm, and an affine upper bound
on the log of the transfer norm, rule out faster quadratic decay of the
paired errors. The index counts transfer steps starting at a fixed tail. -/
theorem no_quadratic_decay_of_transfer
    (b h lambda : ℕ → ℝ) (H H₀ L B B₀ B₁ : ℝ)
    (hb : ∀ n, 0 < b n) (hh : ∀ n, 0 < h n) (hl : ∀ n, 0 < lambda n)
    (hrec : ∀ n, h n * b (n + 1) = lambda n * b n)
    (hlog : ∀ n, Real.log (h n) ≤ H * n + H₀)
    (llog : ∀ n, -L ≤ Real.log (lambda n))
    (blog : ∀ n, Real.log (b n) ≤ -B * (n : ℝ) ^ 2 + B₀ * n + B₁)
    (hgap : H < 2 * B) : False := by
  have hlower (n : ℕ) :
      Real.log (b 0) ≤ Real.log (b n) + H * ((n : ℝ) * (n - 1)) / 2 +
        (H₀ + L) * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := congrArg Real.log (hrec n)
      rw [Real.log_mul (hh n).ne' (hb (n + 1)).ne',
        Real.log_mul (hl n).ne' (hb n).ne'] at hstep
      have hinc : Real.log (b n) ≤ Real.log (b (n + 1)) + (H * n + H₀ + L) := by
        linarith [hlog n, llog n]
      have hstep' :
          H * ((↑n + 1 : ℝ) * (↑n + 1 - 1)) / 2 + (H₀ + L) * (↑n + 1) =
            H * ((n : ℝ) * (n - 1)) / 2 + (H₀ + L) * n + (H * n + H₀ + L) := by
        ring
      rw [Nat.cast_succ, ← Nat.succ_eq_add_one]
      linarith only [ih, hinc, hstep']
  let δ := B - H / 2
  let c := B₀ - H / 2 + H₀ + L
  let d := B₁ - Real.log (b 0)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hpoly (n : ℕ) : δ * (n : ℝ) ^ 2 ≤ c * n + d := by
    dsimp [δ, c, d]
    linarith only [hlower n, blog n]
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) ((|c| + |d|) / δ))
  have hn₁ : 1 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn₂ : |c| + |d| < (n : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hstrict := mul_lt_mul_of_pos_right hn₂ hn₀
  have hlin := mul_le_mul_of_nonneg_right (le_abs_self c) hn₀.le
  have hconst := mul_le_mul_of_nonneg_left hn₁.le (abs_nonneg d)
  have hle := hpoly n
  nlinarith only [hstrict, hlin, hconst, hle, le_abs_self d]

end Thin
