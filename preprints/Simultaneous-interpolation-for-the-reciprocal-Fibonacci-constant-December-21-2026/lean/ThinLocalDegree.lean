module

public import ThinNearMinimal
public import ThinInterpolation
public import ThinEnds

@[expose] public section

open Function Module Polynomial
open scoped BigOperators

namespace Thin

variable {K : Type*} [Field K]

/-- Near-half-degree interpolation with a fixed transfer and a retained
finite divisor for each nonzero kernel row. All inputs to the transfer
endpoint proof and the finite degree count are explicit. -/
theorem localConditions_near_half {ι : Type*} [Fintype ι] (G : ι → K[X])
    (hG : ∀ i, (G i).Monic) (u v : ι → K[X]) (J H loss : ℕ)
    (w₀ wInf : K[X]) (x c : K) (hc : c ≠ 0)
    (hp : ∀ i, PrimitiveMod (G i) (u i) (v i))
    (hg : Pairwise (IsCoprime on G))
    (hx : ∀ i, IsCoprime (G i) (X - C x))
    (i₀ : ι) (hG₀ : G i₀ = X^J) (hu₀ : u i₀ = 1) (hv₀ : v i₀ = w₀)
    (t₀₀ t₀₁ t₁₀ t₁₁ s₀ sInf : K[X])
    (ht₀₀ : t₀₀.natDegree ≤ 2*H) (ht₀₁ : t₀₁.natDegree ≤ 2*H)
    (ht₁₀ : t₁₀.natDegree ≤ 2*H) (ht₁₁ : t₁₁.natDegree ≤ 2*H)
    (h₀₀ : X^J ∣ t₀₀ + t₀₁*w₀ - s₀)
    (h₀₁ : X^J ∣ t₁₀ + t₁₁*w₀ - s₀*(w₀.comp (C c * X)))
    (hInf₀ : X^J ∣ t₀₀.reflect (2*H) + t₀₁.reflect (2*H)*wInf - sInf)
    (hInf₁ : X^J ∣ t₁₀.reflect (2*H) + t₁₁.reflect (2*H)*wInf -
      sInf*(wInf.comp (C (c⁻¹) * X)))
    (hNonzero : ∀ A : K[X] × K[X], A ≠ 0 →
      rowDet A (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A) ≠ 0)
    (hFinite : ∀ N (A : LinearMap.ker (localConditions G hG u v J wInf (N+1))), A ≠ 0 →
      ∃ R : K[X], R ∣ rowDet (forget K A.val)
        (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ (forget K A.val)) ∧ IsCoprime R (X^J) ∧
        (∑ i, (G i).natDegree) + J ≤ R.natDegree + 2*J + loss)
    (N : ℕ) (hN : (∑ i, (G i).natDegree) + J + 2*H + loss ≤ 2*(N+1)) :
    Function.Surjective (localConditions G hG u v J wInf (N+1)) := by
  refine near_half_surjective (localConditions G hG u v J wInf) x H J loss
    (localConditions_shift G hG u v J wInf x hx)
    (localConditions_det G hG u v J wInf hp hg) ?_ N ?_
  · intro n A hA
    let A' := forget K A.val
    have hA' : A' ≠ 0 := fun h => hA (Subtype.ext (forget_injective K h))
    obtain ⟨hf, hi⟩ := (localConditions_eq_zero_iff G hG u v J wInf (n+1) A.val).mp A.property
    have h0 := hf i₀
    rw [hG₀, hu₀, hv₀] at h0
    have hDegree₁ : A'.1.natDegree ≤ n := natDegree_le_index_sub_one A.val.1
    have hDegree₂ : A'.2.natDegree ≤ n := natDegree_le_index_sub_one A.val.2
    have hhi : X^J ∣ contract (reflectRow n A') 1 wInf := hi
    obtain ⟨hz, hdeg, hend⟩ := shifted_det_end_bounds (c := c) (A := A') hc
      hDegree₁ hDegree₂ ht₀₀ ht₀₁ ht₁₀ ht₁₁ h0 hhi h₀₀ h₀₁ hInf₀ hInf₁
    obtain ⟨R, hr, hcop, hcount⟩ := hFinite n A hA
    exact ⟨_, R, hNonzero A' hA', hr, hcop, hz, hdeg, hend,
      by simpa only [finrank_localTargets] using hcount⟩
  · simpa only [finrank_localTargets] using hN

end Thin
