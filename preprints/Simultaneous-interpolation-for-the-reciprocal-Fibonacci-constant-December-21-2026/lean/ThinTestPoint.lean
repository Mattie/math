module

public import ThinJet
public import ThinInterpolation
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Function Module Polynomial
open scoped BigOperators

namespace Thin

variable {K : Type*} [Field K]

theorem exists_test_point [Infinite K] {ι : Type*} [Fintype ι]
    (G : ι → K[X]) (hG : ∀ i, G i ≠ 0) :
    ∃ x : K, ∀ i, IsCoprime (G i) (X - C x) := by
  let p := ∏ i, G i
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hG i)
  have h : ∃ x : K, p.eval x ≠ 0 := by
    by_contra! hall
    exact hp (Polynomial.funext (fun x => by rw [hall, eval_zero]))
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun i => (isCoprime_X_sub_C_of_eval_ne_zero ?_).symm⟩
  intro hi
  have hd : G i ∣ p := Finset.dvd_prod_of_mem G (Finset.mem_univ i)
  obtain ⟨q, hq⟩ := hd
  rw [hq, eval_mul, hi, zero_mul] at hx
  exact hx rfl

theorem primitive_sample_column (x u v : K) (h : u ≠ 0 ∨ v ≠ 0) :
    PrimitiveMod (X - C x) (C u) (C v) := by
  obtain hu | hv := h
  · refine ⟨C (u⁻¹), 0, ?_⟩
    rw [zero_mul, add_zero, ← C_mul, inv_mul_cancel₀ hu, C_1, sub_self]
    exact dvd_zero _
  · refine ⟨0, C (v⁻¹), ?_⟩
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hv, C_1, sub_self]
    exact dvd_zero _

end Thin
