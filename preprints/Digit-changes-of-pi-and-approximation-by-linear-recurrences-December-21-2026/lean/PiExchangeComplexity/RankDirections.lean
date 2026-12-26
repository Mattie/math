import PiExchangeComplexity.RankGap
import PiExchangeComplexity.RankScale
import OAI.NumberTheory.PiExponent.Approximation.GenericFibreRigidity

/-! Modified from OAI017 GenericNormalRigidity and GenericFibreRigidity
(Apache-2.0, see NOTICE). Use mandatory moving columns obtained from the rank bound. -/
namespace OAI.PiExponent
open Module MvPolynomial NormalBasisRigidity

variable {C E : Type*} [Field C] [CharZero C] [IsAlgClosed C]
  [Field E] [Algebra C E] [Algebra.EssFiniteType C E]

theorem constant_zeroth_of_rank_comparison {m : ℕ}
    (φ : MvPolynomial (Fin (m + 1)) C →ₐ[C] E)
    (Q : Ideal (MvPolynomial (Fin (m + 1)) C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (hy : φ (X (0 : Fin (m + 1))) ≠ 0)
    (w cost : Fin (m + 1) → ℝ) (R : ℝ)
    (sep : PiExchange.RankSeparation w cost R)
    (cmp : ∀ A B : Finset (Fin (m + 1)),
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) A →
      IsNormalBasis (K := E)
        (fun j => (polynomialTangent φ Q).mkQ (frameBasis m (φ (X 0)) hy j)) B →
      (∏ j ∈ A, w j) ≤ R ^ A.card * ∏ j ∈ B, cost j) :
    ∃ c : C, X (0 : Fin (m + 1)) - MvPolynomial.C c ∈ Q := by
  have hvan : ∀ p ∈ Q, φ p = 0 := fun p hp => (hker p).mpr hp
  have hd := PiExchange.frameRankGap (φ (X 0)) hy (polynomialTangent φ Q).mkQ
    (Submodule.mkQ_surjective _) (polynomialNormal_mkQ_ne_zero_of_kernel φ Q hker hQ)
    w cost R sep.positive sep.cost_pos sep.gap cmp
  have hconst : ∃ c : C, algebraMap C E c = φ (X (0 : Fin (m + 1))) := by
    rcases hd with hzero | ⟨i, hlog⟩
    · exact constant_of_differential_eq_zero (φ (X 0))
        (differential_eq_zero_of_polynomialTangent φ Q hvan 0
          (fun t ht => hzero t ((Submodule.Quotient.mk_eq_zero _).mpr ht)))
    · exact constant_of_logarithmic_differential (φ (X i.succ)) (φ (X 0))
        (logarithmic_differential_of_polynomialTangent φ Q hvan i.succ 0
          (fun t ht => hlog t ((Submodule.Quotient.mk_eq_zero _).mpr ht)))
  obtain ⟨c, hc⟩ := hconst
  refine ⟨c, (hker _).mp ?_⟩
  simp only [map_sub, MvPolynomial.algHom_C, hc, sub_self]

theorem coordinate_constant_of_rank_comparison {n : ℕ}
    (φ : MvPolynomial (Fin n) C →ₐ[C] E) (Q : Ideal (MvPolynomial (Fin n) C))
    (hker : ∀ p, φ p = 0 ↔ p ∈ Q) (hQ : Q ≠ ⊥)
    (w cost : Fin n → ℝ) (R : ℝ)
    (sep : PiExchange.RankSeparation w cost R)
    (cmp : ∀ A B : Finset (Fin n),
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) A →
      IsNormalBasis (K := E) (genericCoordinateNormals φ Q) B →
      (∏ j ∈ A, w j) ≤ R ^ A.card * ∏ j ∈ B, cost j) :
    ∃ i : Fin n, ∃ c : C, X i - MvPolynomial.C c ∈ Q := by
  obtain ⟨i, h⟩ := PiExchange.ordinaryRankGap (polynomialTangent φ Q).mkQ
    (Submodule.mkQ_surjective _) (polynomialNormal_mkQ_ne_zero_of_kernel φ Q hker hQ)
    w cost R sep.positive sep.cost_pos sep.gap cmp
  have hD := differential_eq_zero_of_polynomialTangent φ Q
    (fun p hp => (hker p).mpr hp) i
    (fun t ht => h t ((Submodule.Quotient.mk_eq_zero _).mpr ht))
  obtain ⟨c, hc⟩ := constant_of_differential_eq_zero (φ (X i)) hD
  refine ⟨i, c, (hker _).mp ?_⟩
  simp only [map_sub, MvPolynomial.algHom_C, hc, sub_self]

end OAI.PiExponent
