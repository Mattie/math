module

public import classify.wallis.All
public import classify.corollary.PiConvs
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

open Real

theorem PiConvs.no_wallis (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ¬ PiConvs.Occurs (PiWallis.r a b) := by
  intro h
  have h4 := ((PiWallis.classification a b ha hb).mp (PiConvs.bound h).le).2.2
  rw [h4] at h
  exact PiConvs.not_four h

namespace PiWallis

private theorem central (s : ℕ) : (s+1:ℚ) * (Nat.centralBinom (s+1) : ℚ) =
    2 * (2*s+1) * (Nat.centralBinom s : ℚ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ s

theorem even_moment (s : ℕ) : m (2*s) = ((2*s).choose s : ℚ) / 4^s := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction s with
  | zero => norm_num [m, Nat.centralBinom]
  | succ s ih =>
    rw [show 2*(s+1) = 2*s+2 by omega, m, ih, pow_succ]
    push_cast
    field_simp
    linear_combination -2 * central s

theorem odd_moment (s : ℕ) : m (2*s+1) = 4^s / ((2*s+1:ℚ) * (2*s).choose s) := by
  rw [← Nat.centralBinom_eq_two_mul_choose]
  induction s with
  | zero => norm_num [m, Nat.centralBinom]
  | succ s ih =>
    have hs : (0:ℚ) < s.centralBinom := by exact_mod_cast Nat.centralBinom_pos s
    have hs' : (0:ℚ) < (s+1).centralBinom := by exact_mod_cast Nat.centralBinom_pos (s+1)
    rw [show 2*(s+1)+1 = 2*s+1+2 by omega, m, ih, pow_succ]
    push_cast
    field_simp
    linear_combination 2 * (2*s+3) * central s

theorem second (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    0 < W a b 0 ∧ 0 < W a b 1 ∧
    J a b = (-1:ℝ)^a * ((W a b 0 : ℝ) * (π/2) - (W a b 1 : ℝ)) ∧
    (((r a b).den : ℝ)^2 * |π - (r a b : ℝ)| ≤ 1 ↔ a = 1 ∧ b = 1 ∧ r a b = 4) ∧
    ¬ PiConvs.Occurs (r a b) ∧
    (16/9 : ℝ)^(a+b) / (8*((a+b : ℕ) + 1 : ℝ)^9) <
      ((r a b).den : ℝ)^2 * |π - (r a b : ℝ)| := by
  refine ⟨W_pos _ _ _ hb (by decide), W_pos _ _ _ hb le_rfl, ?_,
    classification a b ha hb, PiConvs.no_wallis a b ha hb, explicit a b hb⟩
  rw [← expansion a b hb, ← mul_assoc, ← mul_pow]
  norm_num

end PiWallis
