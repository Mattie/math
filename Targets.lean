module

public import Disk
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Filter
namespace Multiplicity
noncomputable section

def wr {K : Type*} [Field K] {n : ℕ} (F : Fin n → PowerSeries K) : PowerSeries K :=
  Matrix.det (Matrix.of fun i j : Fin n => ((fun f : PowerSeries K => PowerSeries.derivative f)^[i.val]) (F j))

theorem wr_one {K : Type*} [Field K] (f : PowerSeries K) :
    wr ![1, f] = PowerSeries.derivative f := by
  simp [wr, Matrix.det_fin_two]

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (α : ℝ)

/-- Newton polygon formulation. The last index includes ties on the closed boundary.
The bridge to geometric zeros counted with multiplicity is a separate proof obligation. -/
def attainable (m : ℕ) : Set ℕ := {k | ∃ F : Fin n → PowerSeries (PadicComplex p),
  LinearIndependent (PadicComplex p) F ∧
  (∀ i, ConvergesOn (F i) ((p : ℝ) ^ α)) ∧
  Last (wr F) ((p : ℝ) ^ α) k ∧
  ∃ f ∈ Submodule.span (PadicComplex p) (Set.range F),
    ∃ t ≥ m, Last f 1 t}

def saving (m k : ℕ) : ℝ := (m : ℝ) - n + 1 - k

def scores (m : ℕ) : Set ℝ :=
  (fun h : ℕ => (padicValNat p h : ℝ) / α - |(h : ℝ) - m|) '' Set.Ici 1

def estimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∃ k g, IsLeast (attainable p n α m) k ∧ IsGreatest (scores p α m) g ∧
    g - C ≤ saving n m k ∧ saving n m k ≤ g + C * Real.log (Real.log m)

def sharp : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ m : ℕ in atTop,
    ∃ k g, IsLeast (attainable p n α m) k ∧ IsGreatest (scores p α m) g ∧
    g + c * Real.log (Real.log m) ≤ saving n m k

def theoremOne : Prop := 2 ≤ n → 0 < α → estimate p n α ∧ (3 ≤ n → sharp p n α)

def theoremTwo : Prop := 0 < α → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
  let b := p ^ j
  let e := ⌈2 * α * b⌉₊
  let m := p ^ e + b
  ∃ k, IsLeast (attainable p 3 α m) k ∧
    |saving 3 m k - (((e : ℝ) + 2 * j) / α - b)| ≤ C

end
end Multiplicity
