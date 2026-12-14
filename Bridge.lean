module

public import Geometric
public import Truncate

@[expose] public section

namespace Multiplicity
open PowerSeries

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {r : ℝ} {n : ℕ} {f : PowerSeries K}

theorem conv_span (hr : 0 < r) (F : Fin n → PowerSeries K) (hc : ∀ i, ConvergesOn (F i) r)
    (hf : f ∈ Submodule.span K (Set.range F)) : ConvergesOn f r := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact hc i
  | zero => simpa using converges_poly hr (0:Polynomial K)
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂ hr
  | smul a x _ hx =>
    rw [smul_eq_C_mul]
    exact ConvergesOn.mul (by simpa using converges_poly hr (Polynomial.C a)) hx hr

def geometricCounts (p : ℕ) [Fact p.Prime] (n : ℕ) (α : ℝ) (m : ℕ) : Set ℕ :=
  { k | ∃ F : Fin n → PowerSeries (PadicComplex p),
    LinearIndependent (PadicComplex p) F ∧ (∀ i, ConvergesOn (F i) ((p:ℝ)^α)) ∧
    HasZeros (wr F) ((p:ℝ)^α) k ∧
    ∃ f ∈ Submodule.span (PadicComplex p) (Set.range F), ∃ t ≥ m, HasZeros f 1 t }

theorem geometric_counts (p : ℕ) [hp : Fact p.Prime] (n : ℕ) {α : ℝ} (ha : 0 < α) (m : ℕ) :
    geometricCounts p n α m = attainable p n α m := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hR := Real.one_lt_rpow h1 ha
  have hr := one_pos.trans hR
  ext k
  constructor
  · rintro ⟨F,hi,hc,hw,f,hf,t,ht,hl⟩
    exact ⟨F,hi,hc,hw.last hr,f,hf,t,ht,hl.last one_pos⟩
  rintro ⟨F,hi,hc,hw,f,hf,t,ht,hl⟩
  have hc' := (Approx.wronskian (U := fun _ => F) hr (fun i => Approx.const (hc i))).conv
  exact ⟨F,hi,hc,hw.zeros hr hc',f,hf,t,ht,
    hl.zeros one_pos ((conv_span hr F hc hf).shrink one_pos hR.le)⟩

#print axioms geometric_counts
end Multiplicity
