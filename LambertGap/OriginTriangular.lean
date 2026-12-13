module

public import LambertGap.OriginPathCost
public import LambertGap.OriginPathSwitch
public import LambertGap.OriginTruncation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Order at zero of the triangular kernel by finite sign-reversing cancellation. -/

namespace LambertGap.Origin

open Polynomial
open scoped BigOperators

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private noncomputable def pathMonomial (src dst : ι → ℕ) {b : ℕ}
    (f : PathFamily ι b) : Polynomial K := by
  classical
  exact if Valid src dst f then
    ((Equiv.Perm.sign f.1 : ℤ) : Polynomial K) * X ^ weight src dst f else 0

private theorem det_triangularFinite_eq_sum (src dst : ι → ℕ) (b : ℕ) :
    (triangularFinite K src dst b).det =
      ∑ f : PathFamily ι b, pathMonomial src dst f := by
  classical
  rw [← Matrix.det_transpose (triangularFinite K src dst b), Matrix.det_apply',
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : ∀ i, src i < dst (σ i)
  · have hentry : ∀ i, (triangularFinite K src dst b).transpose (σ i) i =
        ∑ m : Fin b, (X : Polynomial K) ^ ((m : ℕ) * (dst (σ i) - src i)) := by
      intro i
      rw [Matrix.transpose_apply, triangularFinite, Matrix.of_apply, ite_eq_left (h i)]
      exact (Fin.sum_univ_eq_sum_range
        (fun m : ℕ => (X : Polynomial K) ^ (m * (dst (σ i) - src i))) b).symm
    simp only [hentry, Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hv : Valid src dst ((σ, m) : PathFamily ι b) := h
    rw [pathMonomial, ite_eq_left hv, weight, Finset.prod_pow_eq_pow_sum]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hzero : (∏ j, (triangularFinite K src dst b).transpose (σ j) j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [triangularFinite, hi]
    rw [hzero, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro m _
    have hn : ¬Valid src dst ((σ, m) : PathFamily ι b) := h
    rw [pathMonomial, ite_eq_right hn]

open scoped Classical in
private theorem sum_colliding_eq_zero (src dst : ι → ℕ) (b : ℕ) :
    (∑ f : PathFamily ι b with Valid src dst f ∧ Collision src dst f,
      (pathMonomial src dst f : Polynomial K)) = 0 := by
  classical
  obtain ⟨switch, hs⟩ := exists_collisionInvolution (b := b) src dst
  apply Finset.sum_involution (fun f _ => switch f)
  · intro f hf
    obtain ⟨hv, hc⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨hv', _, _, hw, hsign⟩ := hs f hv hc
    simp only [pathMonomial, ite_eq_left hv, ite_eq_left hv', hw, hsign, Units.val_neg,
      Int.cast_neg, neg_mul, add_neg_cancel]
  · intro f hf _ hfixed
    obtain ⟨hv, hc⟩ := (Finset.mem_filter.mp hf).2
    have hsign := (hs f hv hc).2.2.2.2
    rw [hfixed] at hsign
    have hz := congrArg (fun u : ℤˣ => (u : ℤ)) hsign
    rw [Units.val_neg] at hz
    have hn : (Equiv.Perm.sign f.1 : ℤ) ≠ 0 := Units.ne_zero _
    omega
  · intro f hf
    obtain ⟨hv, hc⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs f hv hc).1, (hs f hv hc).2.1⟩
  · intro f hf
    obtain ⟨hv, hc⟩ := (Finset.mem_filter.mp hf).2
    exact (hs f hv hc).2.2.1

/-- The truncated triangular determinant is divisible by the full sum of the
binomial costs of its cuts. -/
theorem pow_dvd_det_triangularFinite (src dst : ι → ℕ) (L b : ℕ) :
    (X : Polynomial K) ^ pathCost src dst L ∣ (triangularFinite K src dst b).det := by
  classical
  rw [det_triangularFinite_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ) (p := fun f => Valid src dst f ∧ Collision src dst f),
    sum_colliding_eq_zero, zero_add]
  apply Finset.dvd_sum
  intro f hf
  by_cases hv : Valid src dst f
  · have hc : ¬Collision src dst f := fun h => (Finset.mem_filter.mp hf).2 ⟨hv, h⟩
    rw [pathMonomial, ite_eq_left hv]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (pathCost_le_weight src dst f L hv hc)) _
  · rw [pathMonomial, ite_eq_right hv]
    exact dvd_zero _

/-- The triangular rational minor has at least the binomial cut order at zero. -/
theorem orderTop_det_triangularRational (src dst : ι → ℕ) (L : ℕ) :
    ((pathCost src dst L : ℤ) : WithTop ℤ) ≤
      (RootLocal.rationalAtRoot 0 (triangularRational K src dst).det).orderTop :=
  orderTop_triangularRational_of_dvd K src dst _
    (pow_dvd_det_triangularFinite src dst L _)

end LambertGap.Origin
