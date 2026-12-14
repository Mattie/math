module

public import Approx
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section

namespace Multiplicity
open PowerSeries Matrix
variable {K : Type*} [Field K] {n : ℕ}

noncomputable def Dn (i : ℕ) : PowerSeries K →ₗ[K] PowerSeries K :=
  (PowerSeries.derivative.toLinearMap : PowerSeries K →ₗ[K] PowerSeries K) ^ i

theorem Dn_apply (i : ℕ) (f : PowerSeries K) :
    Dn i f = ((fun x : PowerSeries K => PowerSeries.derivative x)^[i]) f := by
  rw [Dn, Module.End.pow_apply]; rfl

theorem wr_independent {F : Fin n → PowerSeries K} (hw : wr F ≠ 0) :
    LinearIndependent K F := by
  let A := Matrix.of fun i j : Fin n => Dn i.val (F j)
  have hdet : A.det ≠ 0 := by simpa only [A, Dn_apply, wr] using hw
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hv : A *ᵥ (fun j => C (c j)) = 0 := by
    funext j
    have e := congrArg (Dn j.val (K := K)) hc
    simp only [map_sum, map_smul, map_zero] at e
    change ∑ k, Dn j.val (F k) * C (c k) = 0
    rw [← e]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_comm]
      ext l
      simp [coeff_C_mul]
  have h := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hv) i
  simpa using congrArg constantCoeff h

theorem wr_split (F : Fin n → PowerSeries K) (f g : PowerSeries K) :
    wr (Fin.cons (f+g) F) = wr (Fin.cons f F) + wr (Fin.cons g F) := by
  simp only [wr, ← Dn_apply, Matrix.det_succ_column_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.of_apply, Fin.cons_zero, map_add, mul_add, add_mul]
  have e (x : PowerSeries K) :
      (Matrix.of fun a b : Fin (n+1) => Dn a.val (Fin.cons (α := fun _ => PowerSeries K) x F b)).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b : Fin n => Dn (i.succAbove a).val (F b) := by
    ext a b : 1
    simp
  rw [e, e, e]

variable {p : ℕ} [Fact p.Prime] {α : ℝ} {m k : ℕ}

theorem mem_attainable (F : Fin (n+1) → PowerSeries (PadicComplex p))
    (hf : ∀ i, ConvergesOn (F i) ((p:ℝ)^α))
    (hw : Last (wr F) ((p:ℝ)^α) k) (hm : Last (F 0) 1 m) :
    k ∈ attainable p (n+1) α m := by
  have hn : wr F ≠ 0 := by
    intro h
    have := hw.pos
    simp [h, weight] at this
  exact ⟨F, wr_independent hn, hf, hw, F 0, Submodule.subset_span ⟨0,rfl⟩, m, le_rfl, hm⟩

end Multiplicity
