module

public import Augment

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n m B : ℕ} [Fact p.Prime] {γ : ℝ}

/-- Preliminary estimate in the first half of (4), without normalizing
the low columns. Each step uses just one power of the minimum norm. -/
theorem window_lower (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (hB : 1 ≤ B) (hm : 2^n*B < m)
    (hg : ∀ i, (g i).natDegree ≤ B) (hf : Window m B f)
    (h0 : 0 ≤ γ) (hγ : FloorNorm p m (2^n*B) γ) :
    γ^n * gn 1 (initial g) * gn 1 f ≤ gn 1 (initial (appendCol g f)) := by
  induction n generalizing B f with
  | zero =>
    rw [init_single]
    simp [initial,gn_one]
  | succ n ih =>
    by_cases hz : g 0 = 0
    · rw [init_zero g hz,gn_zero,mul_zero,zero_mul];exact gn_nonneg one_pos _
    have hp := gn_pos one_pos hz
    have hwidth : 2^n*(2*B) = 2^(n+1)*B := by rw [pow_succ,mul_assoc]
    have hw : 2*B ≤ 2^(n+1)*B := by
      rw [← hwidth]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hpair := pair_window (hg 0) hf (hw.trans_lt hm)
      (γ := γ) (fun t h₁ h₂ => hγ t (by omega) (by omega))
    have hlow (i : Fin n) : (lowerCols g i).natDegree ≤ 2*B :=
      (pair_degree (g 0) (g i.succ)).trans (by have := hg 0;have := hg i.succ;omega)
    have h := ih (lowerCols g) (pairW (g 0) f) (by omega) (by rwa [hwidth]) hlow
      (hf.pair hB (hg 0)) (by rwa [hwidth])
    rw [aug_step g f hz,gn_mul one_pos,gn_pow one_pos] at h
    have he : gn 1 (g 0)^n * gn 1 (initial g) = gn 1 (g 0) * gn 1 (initial (lowerCols g)) := by
      have he := congrArg (gn 1) (init_step g hz)
      rw [gn_mul one_pos,gn_pow one_pos,gn_mul one_pos] at he
      exact he
    apply le_of_mul_le_mul_left _ (pow_pos hp n)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hpair
      (mul_nonneg (pow_nonneg h0 n) (gn_nonneg one_pos _))).trans h)
    rw [pow_succ]
    exact le_of_eq (by linear_combination γ^n * γ * gn 1 f * he)
#print axioms window_lower
end Multiplicity
