module

public import PairPeak
public import CancelWr

@[expose] public section

namespace Multiplicity
open Polynomial
variable {K : Type*} [Field K] {g f : K[X]} {m B : ℕ}

def Window (m B : ℕ) (f : K[X]) : Prop :=
  f.natDegree ≤ m+B ∧ X^(m-B) ∣ f

theorem pair_degree (g f : K[X]) : (pairW g f).natDegree ≤ g.natDegree+f.natDegree := by
  unfold pairW
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (Nat.add_le_add_left (by have := natDegree_derivative_le f;omega) _)
  apply natDegree_mul_le.trans
  have := natDegree_derivative_le g
  omega

theorem Window.pair (hf : Window m B f) (hb : 1 ≤ B) (hg : g.natDegree ≤ B) :
    Window m (2*B) (pairW g f) := by
  obtain ⟨hdeg,hd⟩ := hf
  constructor
  · exact (pair_degree g f).trans (by omega)
  apply dvd_sub
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow X (show m-2*B ≤ m-B-1 by omega)).trans
      (pow_sub_one_dvd_derivative_of_pow_dvd hd)) _
  exact dvd_mul_of_dvd_left ((pow_dvd_pow X (show m-2*B ≤ m-B by omega)).trans hd) _

variable {p : ℕ} [Fact p.Prime] {γ : ℝ}

def FloorNorm (p m B : ℕ) [Fact p.Prime] (γ : ℝ) : Prop :=
  ∀ t : ℕ, m ≤ t+B → t ≤ m+B → γ ≤ ‖(t:PadicComplex p)‖

theorem pair_window {u v : (PadicComplex p)[X]} (hg : u.natDegree ≤ B) (hf : Window m B v)
    (hm : 2*B < m) (hγ : FloorNorm p m (2*B) γ) :
    gn 1 u * gn 1 v * γ ≤ gn 1 (pairW u v) := by
  by_cases hu : u = 0
  · rw [hu,gn_zero,zero_mul,zero_mul];exact gn_nonneg one_pos _
  by_cases hv : v = 0
  · rw [hv,gn_zero,mul_zero,zero_mul];exact gn_nonneg one_pos _
  obtain ⟨i,hi,hi'⟩ := poly_last one_pos hu
  obtain ⟨j,hj,hj'⟩ := poly_last one_pos hv
  obtain ⟨hdeg,hd⟩ := hf
  have hmin : m-B ≤ j := by
    by_contra! h
    have := hj'.pos
    simp [weight, X_pow_dvd_iff.mp hd j h] at this
  exact (mul_le_mul_of_nonneg_left (hγ (j-i) (by omega) (by omega))
    (mul_nonneg (gn_nonneg one_pos u) (gn_nonneg one_pos v))).trans
    (peak_diff u v hi' hj' (by omega))
end Multiplicity
