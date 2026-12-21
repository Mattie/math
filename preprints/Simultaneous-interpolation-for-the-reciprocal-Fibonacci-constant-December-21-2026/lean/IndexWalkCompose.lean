module

public import Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureScout

namespace FibFrame

variable {R : Type*} [CommRing R]

theorem indexBlock_mat_mul (M N : Block R) : (M.mul N).mat = M.mat * N.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Block.mat, Block.mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem indexBlock_mat_scale (c : R) (M : Block R) : (M.scale c).mat = c • M.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Block.mat, Block.scale]

omit [CommRing R] in
theorem indexBlock_mat_injective : Function.Injective (Block.mat (R := R)) := by
  intro M N h
  have hh (i j : Fin 2) := congrFun (congrFun h i) j
  have ha : M.a = N.a := hh 0 0
  have hb : M.b = N.b := hh 0 1
  have hc : M.c = N.c := hh 1 0
  have hd : M.d = N.d := hh 1 1
  cases M
  cases N
  congr

def indexFrameBlock (a h t : ℕ) : Block ℚ :=
  ⟨Q a h t, P a h t, Q a h (t+1), P a h (t+1)⟩

theorem indexFrameBlock_det_ne_zero (a h t : ℕ) :
    (indexFrameBlock a h t).mat.det ≠ 0 := by
  rw [Block.det_mat]
  simpa [indexFrameBlock, Block.det, wr, mul_comm] using wr_ne a h t

/-- Two normalized paths between the same frames have equal normalized
transfer. The only cancellation is the nonsingular source frame. -/
theorem indexWalk_unique (a h t : ℕ) (M N : Block ℚ)
    (hQ : M.act (Q a h t, Q a h (t+1)) = N.act (Q a h t, Q a h (t+1)))
    (hP : M.act (P a h t, P a h (t+1)) = N.act (P a h t, P a h (t+1))) :
    M = N := by
  let S := (indexFrameBlock a h t).mat
  have hSmat : M.mat * S = N.mat * S := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [S,indexFrameBlock,Block.mat,Matrix.mul_apply,Fin.sum_univ_two,Block.act] using congrArg Prod.fst hQ
    · simpa [S,indexFrameBlock,Block.mat,Matrix.mul_apply,Fin.sum_univ_two,Block.act] using congrArg Prod.fst hP
    · simpa [S,indexFrameBlock,Block.mat,Matrix.mul_apply,Fin.sum_univ_two,Block.act] using congrArg Prod.snd hQ
    · simpa [S,indexFrameBlock,Block.mat,Matrix.mul_apply,Fin.sum_univ_two,Block.act] using congrArg Prod.snd hP
  apply indexBlock_mat_injective
  have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr (indexFrameBlock_det_ne_zero a h t)
  have hc := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℚ => T * S⁻¹) hSmat
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS, Matrix.mul_one] using hc


structure IndexState where
  a : ℕ
  h : ℕ
  t : ℕ

def IndexState.k (s : IndexState) : ℚ :=
  facF s.a * facF (s.a+2*s.h+s.t+1)

theorem IndexState.k_ne (s : IndexState) : s.k ≠ 0 :=
  mul_ne_zero (fac_ne _) (fac_ne _)

def IndexState.frame (s : IndexState) (u v : ℚ) : ℚ × ℚ :=
  (row s.a s.h s.t (test u v), row s.a s.h (s.t+1) (test u v))

/-- A normalized path retains its denominator factors and the telescoping
Fibonacci factorial weights at its endpoints. -/
structure IndexPath (s t : IndexState) where
  edge : Block ℚ
  den : ℚ
  identity : ∀ u v, (s.k * den) • edge.act (s.frame u v) = t.k • t.frame u v

def IndexPath.start (s : IndexState) : IndexPath s s :=
  ⟨Block.eye, 1, by intro u v; simp⟩

def IndexPath.trans {s t w : IndexState} (P : IndexPath s t) (Q : IndexPath t w) :
    IndexPath s w where
  edge := Q.edge.mul P.edge
  den := P.den * Q.den
  identity := by
    intro u v
    rw [Block.act_mul, ← mul_assoc, mul_smul, smul_comm, ← Block.act_smul,
      P.identity, Block.act_smul, smul_comm, ← mul_smul, Q.identity]

theorem indexWalk_scaled (k : ℚ) (M : Block ℚ) (x : ℚ × ℚ) :
    (M.scale k).act x = k • M.act x :=
  Block.act_scale M k x

/-- Cross-multiplied path identity. Neither path denominator needs to be
inverted when the identity is transported to a residue ring. -/
theorem indexPath_equal {s t : IndexState} (P Q : IndexPath s t) :
    P.edge.scale P.den = Q.edge.scale Q.den := by
  apply indexWalk_unique s.a s.h s.t
  · rw [indexWalk_scaled, indexWalk_scaled]
    have h := (P.identity 1 0).trans (Q.identity 1 0).symm
    rw [mul_smul, mul_smul, smul_right_inj s.k_ne] at h
    exact h
  · rw [indexWalk_scaled, indexWalk_scaled]
    have h := (P.identity 0 (-1)).trans (Q.identity 0 (-1)).symm
    rw [mul_smul, mul_smul, smul_right_inj s.k_ne] at h
    exact h

namespace IndexPath

def reindex {a b c d : IndexState} (h₁ : a = c) (h₂ : b = d) (P : IndexPath a b) :
    IndexPath c d := by
  cases h₁
  cases h₂
  exact P

@[simp] theorem reindex_edge {a b c d : IndexState} (h₁ : a = c) (h₂ : b = d)
    (P : IndexPath a b) : (reindex h₁ h₂ P).edge = P.edge := by
  cases h₁
  cases h₂
  rfl

@[simp] theorem reindex_den {a b c d : IndexState} (h₁ : a = c) (h₂ : b = d)
    (P : IndexPath a b) : (reindex h₁ h₂ P).den = P.den := by
  cases h₁
  cases h₂
  rfl

end IndexPath
end FibFrame
