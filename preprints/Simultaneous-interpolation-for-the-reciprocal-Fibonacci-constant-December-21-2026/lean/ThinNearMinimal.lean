module

public import ThinBounds
public import ThinSurjectivity

@[expose] public section

open Module Polynomial

namespace Thin

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [Module.Finite K E]

/-- Uniform loss in the shifted determinant produces a uniform gap between
half the number of constraints and a sufficient interpolation degree.
At each nonzero kernel row, the hypotheses describe the normalized shifted
determinant and its retained finite divisor. -/
theorem near_half_surjective
    (F : ∀ k, Rows K k →ₗ[K] E) (x : K) (H J loss : ℕ)
    (hcompat : ∀ k (A : Rows K k), F (k + 1) (linearShift x k A) = 0 ↔ F k A = 0)
    (hdet : ∀ {k l} (A : LinearMap.ker (F k)) (B : LinearMap.ker (F l)),
      rowDet (forget K A.val) (forget K B.val) ≠ 0 → finrank K E + 2 ≤ k + l)
    (hshift : ∀ N (A : LinearMap.ker (F (N + 1))), A ≠ 0 →
      ∃ p G : K[X], p ≠ 0 ∧ G ∣ p ∧ IsCoprime G (X ^ J) ∧
        X ^ J ∣ p ∧ p.natDegree ≤ 2 * (N + H) ∧
        X ^ J ∣ p.reflect (2 * (N + H)) ∧
        finrank K E ≤ G.natDegree + 2 * J + loss)
    (N : ℕ) (hN : finrank K E + 2 * H + loss ≤ 2 * (N + 1)) :
    Function.Surjective (F (N + 1)) := by
  obtain ⟨a, _, _, ha, honto⟩ := rank_of_row_conditions F x hcompat hdet
  have := Module.nontrivial_of_finrank_pos ha
  obtain ⟨A, hA⟩ := exists_ne (0 : LinearMap.ker (F (a + 1)))
  obtain ⟨p, G, hp, hfin, hcop, hz, hdeg, hinf, hc⟩ := hshift a A hA
  have ha' := degree_lower_of_shifted_det hp hfin hcop hz hdeg hinf hc
  apply honto
  omega

end Thin
