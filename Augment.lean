module

public import Window

@[expose] public section

namespace Multiplicity
open Polynomial
variable {K : Type*} {n : ℕ}

def appendCol (g : Fin n → K) (f : K) : Fin (n+1) → K :=
  Fin.snoc (α := fun _ => K) g f

@[simp] theorem append_low (g : Fin n → K) (f : K) (i : Fin n) :
    appendCol g f i.castSucc = g i := by simp [appendCol]

@[simp] theorem append_high (g : Fin n → K) (f : K) :
    appendCol g f (Fin.last n) = f := by simp [appendCol]

@[simp] theorem append_zero (g : Fin (n+1) → K) (f : K) :
    appendCol g f 0 = g 0 := by simp [appendCol]

variable {p : ℕ} [Fact p.Prime]

noncomputable def lowerCols (g : Fin (n+1) → (PadicComplex p)[X]) :=
  fun i : Fin n => pairW (g 0) (g i.succ)

theorem aug_step (g : Fin (n+1) → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (hg : g 0 ≠ 0) :
    initial (appendCol (lowerCols g) (pairW (g 0) f)) =
      (g 0)^n * initial (appendCol g f) := by
  have h := init_pair (appendCol g f) (by rwa [append_zero])
  rw [append_zero] at h
  rw [← h]
  congr 1
  funext i
  cases i using Fin.lastCases with
  | last => rw [append_high, Fin.succ_last,append_high]
  | cast i => rw [append_low, ← Fin.castSucc_succ, append_low]; rfl

theorem init_zero (g : Fin (n+1) → (PadicComplex p)[X]) (hg : g 0 = 0) : initial g = 0 := by
  unfold initial
  apply mul_eq_zero_of_right
  apply Matrix.det_eq_zero_of_column_eq_zero 0
  intro i
  simp [hg]

theorem init_single (g : Fin 0 → (PadicComplex p)[X]) (f : (PadicComplex p)[X]) :
    initial (appendCol g f) = f := by
  rw [ordinary_init, Matrix.det_fin_one]
  change appendCol g f (Fin.last 0) = _
  exact append_high g f
end Multiplicity
