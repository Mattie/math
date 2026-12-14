module

public import ProductLast
public import PolyWr

@[expose] public section

namespace Multiplicity
open Polynomial
variable {K : Type*} [NormedField K] {r : ℝ} {P : K[X]} {i : ℕ}

theorem coeff_gn (P : K[X]) (i : ℕ) : ‖P.coeff i‖ ≤ gn 1 P := by
  have h : ‖P.coeff i‖ * (1:ℝ)^i ≤ gn 1 P :=
    P.le_gaussNorm (NormedField.toAbsoluteValue K) zero_le_one i
  simpa using h

theorem gn_weight (hr : 0 < r) (P : K[X]) (i : ℕ) :
    weight (P:PowerSeries K) r i ≤ gn r P := by
  rw [weight,coeff_coe]
  exact P.le_gaussNorm (NormedField.toAbsoluteValue K) hr.le i

theorem gn_of_last (hr : 0 < r) (h : Last (P:PowerSeries K) r i) :
    gn r P = weight (P:PowerSeries K) r i := by
  apply le_antisymm _ (gn_weight hr _ _)
  obtain ⟨j,hj⟩ := P.exists_eq_gaussNorm (NormedField.toAbsoluteValue K) r
  rw [gn,hj]
  have h' := h.le j
  rw [weight, coeff_coe] at h'
  exact h'

theorem peak (h : Last (P:PowerSeries K) 1 i) :
    ‖P.coeff i‖ = gn 1 P := by
  rw [gn_of_last one_pos h]; simp [weight]

theorem poly_last (hr : 0 < r) (hp : P ≠ 0) :
    ∃ i ≤ P.natDegree, Last (P:PowerSeries K) r i := by
  obtain ⟨i,hi⟩ := (converges_poly hr P).exists_last (by simpa using hp) hr
  refine ⟨i,?_,hi⟩
  by_contra! h
  have := hi.pos
  simp [weight,coeff_eq_zero_of_natDegree_lt h] at this

variable [IsUltrametricDist K]

theorem Last.pow {f : PowerSeries K} (h : Last f r i) (hr : 0 < r) (n : ℕ) :
    Last (f^n) r (n*i) := by
  induction n with
  | zero => simpa using last_pow_C hr (one_ne_zero (α := K)) 0
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h hr

noncomputable def ep (P : K[X]) := X * derivative P

omit [IsUltrametricDist K] in
theorem ep_coeff (P : K[X]) (k : ℕ) : (ep P).coeff k = P.coeff k * k := by
  cases k with
  | zero => simp [ep]
  | succ i => rw [ep,coeff_X_mul,coeff_derivative]; simp

theorem gn_ep (P : K[X]) : gn 1 (ep P) ≤ gn 1 P := by
  obtain ⟨i,h⟩ := (ep P).exists_eq_gaussNorm (NormedField.toAbsoluteValue K) 1
  rw [gn,h,one_pow,mul_one]
  change ‖(ep P).coeff i‖ ≤ _
  rw [ep_coeff,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K i)).trans
    (coeff_gn P i)
end Multiplicity
