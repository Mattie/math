module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

open Module

namespace Thin

/-- The degree filtration is indexed by the number of allowed coefficients,
so index zero represents the zero space. Before index `b`, at most one
dimension can enter the kernel at each step after `a`. At every step,
at most two dimensions can enter. -/
theorem surjective_of_kernel_growth
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [Module.Finite K E]
    {V : ℕ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, Module.Finite K (V k)]
    (F : ∀ k, V k →ₗ[K] E) (a b : ℕ)
    (hV : ∀ k, finrank K (V k) = 2 * k)
    (hab : a ≤ b) (hE : finrank K E = a + b)
    (hstart : finrank K (LinearMap.ker (F a)) = 0)
    (hsmall : ∀ k, a ≤ k → k < b →
      finrank K (LinearMap.ker (F (k + 1))) ≤ finrank K (LinearMap.ker (F k)) + 1)
    (hall : ∀ k, finrank K (LinearMap.ker (F (k + 1))) ≤
      finrank K (LinearMap.ker (F k)) + 2)
    {k : ℕ} (hk : b ≤ k) : Function.Surjective (F k) := by
  have hfirst (j : ℕ) (hj : a ≤ j) (hjb : j ≤ b) :
      finrank K (LinearMap.ker (F j)) ≤ j - a := by
    induction j with
    | zero => have : a = 0 := by omega
              subst a
              omega
    | succ j ih =>
      by_cases heq : j + 1 = a
      · rw [heq, hstart]
        exact Nat.zero_le _
      · have hj' : a ≤ j := by omega
        have hh := ih hj' (by omega)
        have hs := hsmall j hj' (by omega)
        omega
  have hlast (j : ℕ) (hj : b ≤ j) :
      finrank K (LinearMap.ker (F j)) + a + b ≤ 2 * j := by
    induction j with
    | zero =>
      have hh := hfirst 0 (by omega) (by omega)
      omega
    | succ j ih =>
      by_cases heq : j + 1 = b
      · have hh := hfirst (j + 1) (by omega) (by omega)
        omega
      · have hh := ih (by omega)
        have hs := hall j
        omega
  have hr := (F k).finrank_range_add_finrank_ker
  rw [hV] at hr
  have hr' := Submodule.finrank_le (LinearMap.range (F k))
  have hk' := hlast k hk
  apply LinearMap.range_eq_top.mp
  exact Submodule.eq_top_of_finrank_eq (by omega)

end Thin
