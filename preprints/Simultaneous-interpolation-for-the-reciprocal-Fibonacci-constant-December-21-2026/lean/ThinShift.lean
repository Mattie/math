module

public import ThinRows
public import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section

open Module Polynomial

namespace Thin

noncomputable section

variable {K : Type*} [Field K]

private theorem linearFactor_ne_zero (x : K) : X - C x ≠ 0 :=
  (monic_X_sub_C x).ne_zero

theorem degreeLT_mul_linear (x : K) {k : ℕ} (p : degreeLT K k) :
    (X - C x) * p.val ∈ degreeLT K (k + 1) := by
  rw [mem_degreeLT]
  have h := mem_degreeLT.mp p.property
  calc
    _ ≤ (X - C x).degree + p.val.degree := degree_mul_le _ _
    _ = p.val.degree + 1 := by rw [degree_X_sub_C, add_comm]
    _ < ↑(k + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact WithBot.add_lt_add_right (by simp) h

def linearShift (x : K) (k : ℕ) : Rows K k →ₗ[K] Rows K (k + 1) :=
  let s : degreeLT K k →ₗ[K] degreeLT K (k + 1) :=
    { toFun p := ⟨(X - C x) * p.val, degreeLT_mul_linear x p⟩
      map_add' p q := Subtype.ext (mul_add (X - C x) p.val q.val)
      map_smul' c p := Subtype.ext (mul_smul_comm c (X - C x) p.val) }
  s.prodMap s

theorem linearShift_injective (x : K) (k : ℕ) :
    Function.Injective (linearShift x k) := by
  intro A B h
  apply forget_injective K
  apply Prod.ext
  · apply mul_left_cancel₀ (linearFactor_ne_zero x)
    exact congrArg (fun (P : Rows K (k + 1)) => P.1.val) h
  · apply mul_left_cancel₀ (linearFactor_ne_zero x)
    exact congrArg (fun (P : Rows K (k + 1)) => P.2.val) h

private theorem exists_linearFactor_quotient (x : K) {k : ℕ}
    (p : degreeLT K (k + 1)) (h : p.val.eval x = 0) :
    ∃ q : degreeLT K k, p.val = (X - C x) * q.val := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr h
  refine ⟨⟨q, mem_degreeLT.mpr ?_⟩, hq⟩
  have hd := mem_degreeLT.mp p.property
  rw [hq, degree_mul, degree_X_sub_C, add_comm, Nat.cast_add, Nat.cast_one] at hd
  by_contra! hq'
  exact (not_le_of_gt hd) (add_le_add_left hq' 1)

theorem exists_linearShift_of_eval_zero (x : K) {k : ℕ} (B : Rows K (k + 1))
    (h : evalRows K x (k + 1) B = 0) :
    ∃ A, linearShift x k A = B := by
  obtain ⟨p, hp⟩ := exists_linearFactor_quotient x B.1 (congrArg Prod.fst h)
  obtain ⟨q, hq⟩ := exists_linearFactor_quotient x B.2 (congrArg Prod.snd h)
  exact ⟨(p, q), Prod.ext (Subtype.ext hp.symm) (Subtype.ext hq.symm)⟩

theorem eval_linearShift (x : K) (k : ℕ) (A : Rows K k) :
    evalRows K x (k + 1) (linearShift x k A) = 0 := by
  apply Prod.ext
  · change ((X - C x) * A.1.val).eval x = 0
    simp
  · change ((X - C x) * A.2.val).eval x = 0
    simp

variable {E : Type*} [AddCommGroup E] [Module K E]
variable (F : ∀ k, Rows K k →ₗ[K] E) (x : K)

def evalKer (k : ℕ) : LinearMap.ker (F k) →ₗ[K] K × K :=
  (evalRows K x k).comp (LinearMap.ker (F k)).subtype

set_option maxHeartbeats 600000 in
theorem finrank_kernel_step (k : ℕ)
    (hcompat : ∀ A : Rows K k, F (k + 1) (linearShift x k A) = 0 ↔ F k A = 0) :
    finrank K (LinearMap.ker (F (k + 1))) =
      finrank K (LinearMap.ker (F k)) +
        finrank K (LinearMap.range (evalKer F x (k + 1))) := by
  let f : LinearMap.ker (F k) →ₗ[K] Rows K (k + 1) :=
    (linearShift x k).comp (LinearMap.ker (F k)).subtype
  let L : LinearMap.ker (F k) →ₗ[K] LinearMap.ker (F (k + 1)) :=
    f.codRestrict _ (fun A => (hcompat A.val).mpr A.property)
  have hinj : Function.Injective L := by
    intro A B h
    have hrows : linearShift x k A.val = linearShift x k B.val :=
      congrArg Subtype.val h
    exact Subtype.ext (linearShift_injective x k hrows)
  have hrange : LinearMap.range L = LinearMap.ker (evalKer F x (k + 1)) := by
    apply le_antisymm
    · rintro B ⟨A, rfl⟩
      exact eval_linearShift x k A.val
    · intro B hB
      have hB0 : evalRows K x (k + 1) B.val = 0 := hB
      obtain ⟨A, hA⟩ := exists_linearShift_of_eval_zero x B.val hB0
      have hker : F k A = 0 := (hcompat A).mp (by rw [hA]; exact B.property)
      exact ⟨⟨A, hker⟩, Subtype.ext hA⟩
  have h := LinearMap.finrank_range_of_inj hinj
  rw [hrange] at h
  have hh := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := LinearMap.ker (F (k + 1))) (V₂ := K × K) (evalKer F x (k + 1))
  omega

end

end Thin
