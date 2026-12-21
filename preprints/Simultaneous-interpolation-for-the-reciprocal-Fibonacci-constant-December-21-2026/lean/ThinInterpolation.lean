module

public import ThinSurjectivity
public import ThinConditions

@[expose] public section

open Function Module Polynomial
open scoped BigOperators

namespace Thin

variable {K : Type*} [Field K]

private theorem val_eq_zero_at_index_zero (p : degreeLT K 0) : p.val = 0 := by
  by_contra h
  have hp := mem_degreeLT.mp p.property
  have hi := (natDegree_lt_iff_degree_lt h).mpr hp
  omega

theorem natDegree_le_index_sub_one {k : ℕ} (p : degreeLT K k) :
    p.val.natDegree ≤ k - 1 := by
  by_cases hz : p.val = 0
  · simp [hz]
  · have hlt := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp p.property)
    omega

private theorem coprime_reversed_linear (x : K) (J : ℕ) :
    IsCoprime (X ^ J) ((X - C x).reflect 1) := by
  apply IsCoprime.pow_left
  refine ⟨C x, 1, ?_⟩
  rw [reflect_sub, reflect_one_X, reflect_C, pow_one]
  ring

set_option maxHeartbeats 700000 in
theorem localConditions_shift {ι : Type*} [Fintype ι] (G : ι → K[X])
    (hG : ∀ i, (G i).Monic) (u v : ι → K[X]) (J : ℕ) (w : K[X]) (x : K)
    (hx : ∀ i, IsCoprime (G i) (X - C x)) :
    ∀ k (A : Rows K k), localConditions G hG u v J w (k + 1) (linearShift x k A) = 0 ↔
      localConditions G hG u v J w k A = 0 := by
  intro k A
  cases k with
  | zero =>
    have hA : A = 0 := Prod.ext (Subtype.ext (val_eq_zero_at_index_zero A.1))
      (Subtype.ext (val_eq_zero_at_index_zero A.2))
    simp [hA]
  | succ k =>
    rw [localConditions_eq_zero_iff, localConditions_eq_zero_iff]
    have hfinite (i : ι) :
        contract (forget K (linearShift x k.succ A)) (u i) (v i) =
          (X - C x) * contract (forget K A) (u i) (v i) := by
      change ((X - C x) * A.1.val) * u i + ((X - C x) * A.2.val) * v i =
        (X - C x) * (A.1.val * u i + A.2.val * v i)
      ring
    have hreflect (p : degreeLT K k.succ) :
        ((X - C x) * p.val).reflect k.succ =
          (X - C x).reflect 1 * p.val.reflect k := by
      have hd : p.val.natDegree ≤ k := natDegree_le_index_sub_one p
      simpa only [Nat.one_add] using
        reflect_mul (X - C x) p.val (natDegree_X_sub_C_le x) hd
    have hinfty :
        contract (((linearShift x k.succ A).1.val).reflect k.succ,
          ((linearShift x k.succ A).2.val).reflect k.succ) 1 w =
          (X - C x).reflect 1 * contract
            (A.1.val.reflect k, A.2.val.reflect k) 1 w := by
      have h₁ : (linearShift x k.succ A).1.val = (X - C x) * A.1.val := rfl
      have h₂ : (linearShift x k.succ A).2.val = (X - C x) * A.2.val := rfl
      rw [h₁, h₂, hreflect A.1, hreflect A.2]
      simp only [contract]
      ring
    simp only [Nat.succ_sub_one]
    rw [hinfty]
    simp only [hfinite, (hx _).dvd_mul_left_iff,
      (coprime_reversed_linear x J).dvd_mul_left_iff]

set_option maxHeartbeats 700000 in
theorem localConditions_det {ι : Type*} [Fintype ι] (G : ι → K[X])
    (hG : ∀ i, (G i).Monic) (u v : ι → K[X]) (J : ℕ) (w : K[X])
    (hp : ∀ i, PrimitiveMod (G i) (u i) (v i))
    (hg : Pairwise (IsCoprime on G))
    {k l : ℕ}
    (A : LinearMap.ker (localConditions G hG u v J w k))
    (B : LinearMap.ker (localConditions G hG u v J w l))
    (hAB : rowDet (forget K A.val) (forget K B.val) ≠ 0) :
    finrank K (LocalTargets G J) + 2 ≤ k + l := by
  let p := rowDet (forget K A.val) (forget K B.val)
  have hk : k ≠ 0 := by
    intro h
    subst k
    have h₁ := val_eq_zero_at_index_zero A.val.1
    have h₂ := val_eq_zero_at_index_zero A.val.2
    exact hAB (by simp [forget, rowDet, h₁, h₂])
  have hl : l ≠ 0 := by
    intro h
    subst l
    have h₁ := val_eq_zero_at_index_zero B.val.1
    have h₂ := val_eq_zero_at_index_zero B.val.2
    exact hAB (by simp [forget, rowDet, h₁, h₂])
  obtain ⟨hAf, hAi⟩ := (localConditions_eq_zero_iff G hG u v J w k A.val).mp A.property
  obtain ⟨hBf, hBi⟩ := (localConditions_eq_zero_iff G hG u v J w l B.val).mp B.property
  have hdiv : (∏ i, G i) ∣ p :=
    Fintype.prod_dvd_of_coprime hg fun i => dvd_rowDet_of_primitive (hp i) (hAf i) (hBf i)
  have hdf := natDegree_le_of_dvd hdiv hAB
  rw [natDegree_prod_of_monic Finset.univ G (fun i _ => hG i)] at hdf
  have hda₁ := natDegree_le_index_sub_one A.val.1
  have hda₂ := natDegree_le_index_sub_one A.val.2
  have hdb₁ := natDegree_le_index_sub_one B.val.1
  have hdb₂ := natDegree_le_index_sub_one B.val.2
  have hbound : p.natDegree ≤ (k - 1) + (l - 1) :=
    natDegree_bound_rowDet hda₁ hda₂ hdb₁ hdb₂
  have hdi : X ^ J ∣ p.reflect ((k - 1) + (l - 1)) :=
    dvd_rowDet_at_infty hda₁ hda₂ hdb₁ hdb₂ hAi hBi
  have hfinal := natDegree_add_le_of_dvd_reflect (p := p) hAB hbound hdi
  rw [finrank_localTargets]
  omega

theorem localConditions_surjective {ι : Type*} [Fintype ι] (G : ι → K[X])
    (hG : ∀ i, (G i).Monic) (u v : ι → K[X]) (J : ℕ) (w : K[X]) (x : K)
    (hp : ∀ i, PrimitiveMod (G i) (u i) (v i))
    (hg : Pairwise (IsCoprime on G))
    (hx : ∀ i, IsCoprime (G i) (X - C x)) :
    ∃ a : ℕ, a ≤ ((∑ i, (G i).natDegree) + J) / 2 ∧
      (∀ d < a, finrank K (LinearMap.ker (localConditions G hG u v J w (d + 1))) = 0) ∧
      0 < finrank K (LinearMap.ker (localConditions G hG u v J w (a + 1))) ∧
      ∀ k, (∑ i, (G i).natDegree) + J - a ≤ k →
        Function.Surjective (localConditions G hG u v J w k) := by
  simpa only [finrank_localTargets] using
    rank_of_row_conditions (localConditions G hG u v J w) x
      (localConditions_shift G hG u v J w x hx) (localConditions_det G hG u v J w hp hg)

end Thin
