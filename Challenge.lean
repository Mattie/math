module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

open Filter
open scoped Topology
namespace Paper
variable (p : ℕ) [Fact p.Prime]

def analytic (f : PowerSeries (PadicComplex p)) (R : ℝ) : Prop :=
  Tendsto (fun j : ℕ => ‖PowerSeries.coeff j f‖ * R^j) atTop (𝓝 0)

def zeros (f : PowerSeries (PadicComplex p)) (R : ℝ) (k : ℕ) : Prop :=
  ∃ P : Polynomial (PadicComplex p), P ≠ 0 ∧
    (P.roots.filter fun z => ‖z‖ ≤ R).card = k ∧
    ∃ u : PowerSeries (PadicComplex p), analytic p u R ∧
      (∀ z : PadicComplex p, ‖z‖ ≤ R → (∑' j : ℕ, PowerSeries.coeff j u * z^j) ≠ 0) ∧
      f = (P : PowerSeries (PadicComplex p)) * u

def counts (n : ℕ) (α : ℝ) (m : ℕ) : Set ℕ :=
  { k | ∃ F : Fin n → PowerSeries (PadicComplex p),
    LinearIndependent (PadicComplex p) F ∧
    (∀ j, analytic p (F j) ((p : ℝ)^α)) ∧
    zeros p (Matrix.det (Matrix.of fun i j : Fin n =>
      ((fun f : PowerSeries (PadicComplex p) => PowerSeries.derivative f)^[i.val]) (F j)))
      ((p : ℝ)^α) k ∧
    ∃ f ∈ Submodule.span (PadicComplex p) (Set.range F), ∃ t ≥ m, zeros p f 1 t }

def scores (α : ℝ) (m : ℕ) : Set ℝ :=
  (fun h : ℕ => (padicValNat p h : ℝ) / α - |(h : ℝ) - m|) '' Set.Ici 1

def first (n : ℕ) (α : ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∃ k g, IsLeast (counts p n α m) k ∧ IsGreatest (scores p α m) g ∧
      g - C ≤ (m : ℝ) - n + 1 - k ∧
      (m : ℝ) - n + 1 - k ≤ g + C * Real.log (Real.log m)) ∧
  (3 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ᶠ m : ℕ in atTop,
    ∃ k g, IsLeast (counts p n α m) k ∧ IsGreatest (scores p α m) g ∧
      g + c * Real.log (Real.log m) ≤ (m : ℝ) - n + 1 - k)

def second (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    let b := p^j
    let e := ⌈2 * α * b⌉₊
    let m := p^e + b
    ∃ k, IsLeast (counts p 3 α m) k ∧
      |((m : ℝ) - (↑(3 : ℕ) : ℝ) + 1 - k) - (((e : ℝ) + 2 * j) / α - b)| ≤ C
end Paper

theorem paper_first (p n : ℕ) [Fact p.Prime] (α : ℝ) (hn : 2 ≤ n) (ha : 0 < α) :
    Paper.first p n α := by sorry

theorem paper_second (p : ℕ) [Fact p.Prime] (α : ℝ) (ha : 0 < α) :
    Paper.second p α := by sorry
