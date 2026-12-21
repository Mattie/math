module

public import ThinShift

@[expose] public section

open Module Polynomial

namespace Thin

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [Module.Finite K E]

/-- The near-minimal rank theorem for linear conditions on polynomial pairs.
`hdet` is the degree obstruction from the total constraint divisor. Its
two added units account for indexing by the number of coefficients. -/
theorem rank_of_row_conditions
    (F : ∀ k, Rows K k →ₗ[K] E) (x : K)
    (hcompat : ∀ k (A : Rows K k), F (k + 1) (linearShift x k A) = 0 ↔ F k A = 0)
    (hdet : ∀ {k l} (A : LinearMap.ker (F k)) (B : LinearMap.ker (F l)),
      rowDet (forget K A.val) (forget K B.val) ≠ 0 → finrank K E + 2 ≤ k + l) :
    ∃ a : ℕ, a ≤ finrank K E / 2 ∧
      (∀ d < a, finrank K (LinearMap.ker (F (d + 1))) = 0) ∧
      0 < finrank K (LinearMap.ker (F (a + 1))) ∧
      ∀ k, finrank K E - a ≤ k → Function.Surjective (F k) := by
  classical
  let r := finrank K E
  have hex : ∃ a, 0 < finrank K (LinearMap.ker (F (a + 1))) := by
    refine ⟨r / 2, ?_⟩
    have hr := (F (r / 2 + 1)).finrank_range_add_finrank_ker
    rw [finrank_rows] at hr
    have h := Submodule.finrank_le (LinearMap.range (F (r / 2 + 1)))
    change _ ≤ r at h
    omega
  let a := Nat.find hex
  have ha : 0 < finrank K (LinearMap.ker (F (a + 1))) := Nat.find_spec hex
  have hamin : ∀ d < a, finrank K (LinearMap.ker (F (d + 1))) = 0 :=
    fun d hd => Nat.eq_zero_of_not_pos (Nat.find_min hex hd)
  have har : a ≤ r / 2 := by
    apply Nat.find_min' hex
    have hr := (F (r / 2 + 1)).finrank_range_add_finrank_ker
    rw [finrank_rows] at hr
    have h := Submodule.finrank_le (LinearMap.range (F (r / 2 + 1)))
    change _ ≤ r at h
    omega
  have hstart : finrank K (LinearMap.ker (F a)) = 0 := by
    cases hindex : a with
    | zero =>
      have h := Submodule.finrank_le (LinearMap.ker (F 0))
      rw [finrank_rows] at h
      omega
    | succ d => exact hamin d (by omega)
  have := Module.nontrivial_of_finrank_pos ha
  obtain ⟨A, hA⟩ := exists_ne (0 : LinearMap.ker (F (a + 1)))
  have hA' : forget K A.val ≠ 0 := by
    intro h
    apply hA
    exact Subtype.ext (forget_injective K h)
  refine ⟨a, har, hamin, ha, fun k hk => ?_⟩
  refine surjective_of_kernel_growth F a (r - a) (finrank_rows K)
    (by omega) (show r = a + (r - a) by omega) hstart ?_ ?_ hk
  · intro j _ hj
    rw [finrank_kernel_step F x j (hcompat j)]
    have hsmall (B : LinearMap.ker (F (j + 1))) :
        rowDet (forget K A.val) (forget K B.val) = 0 := by
      by_contra hb
      have hh := hdet A B hb
      change r + 2 ≤ a + 1 + (j + 1) at hh
      omega
    have hrange : finrank K (LinearMap.range (evalKer F x (j + 1))) ≤ 1 := by
      apply finrank_le_one_of_det_zero
      rintro ⟨_, ⟨B, rfl⟩⟩ ⟨_, ⟨C, rfl⟩⟩
      have hBC := rowDet_eq_zero_of_common hA' (hsmall B) (hsmall C)
      simpa [evalKer, evalRows, forget, rowDet] using congrArg (Polynomial.eval x) hBC
    omega
  · intro j
    rw [finrank_kernel_step F x j (hcompat j)]
    have h := Submodule.finrank_le (LinearMap.range (evalKer F x (j + 1)))
    have h2 : finrank K (K × K) = 2 := by
      rw [Module.finrank_prod]
      simp
    rw [h2] at h
    omega

end Thin
