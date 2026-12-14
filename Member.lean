module

public import Frame
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n k i : ℕ} [Fact p.Prime] {s r : ℝ}

theorem last_perm (g : Fin n → (PadicComplex p)[X]) (σ : Equiv.Perm (Fin n))
    (hs : 0 < s) (hw : Last (initial g : PowerSeries (PadicComplex p)) s k) :
    Last (initial (g ∘ σ) : PowerSeries (PadicComplex p)) s k := by
  let M := Matrix.of fun i j : Fin n => (derivative^[i.val]) (g j)
  have he : initial (g ∘ σ) = C (↑(Equiv.Perm.sign σ : ℤ) : PadicComplex p) * initial g := by
    rw [ordinary_init,ordinary_init,map_intCast]
    exact Matrix.det_permute' σ M
  rw [he]
  exact last_constant hs (by exact_mod_cast (Equiv.Perm.sign σ).ne_zero) hw

theorem choose_member (g : Fin (n+1) → (PadicComplex p)[X]) (hs : 0 < s)
    (hw : Last (initial g : PowerSeries (PadicComplex p)) s k)
    (f : PowerSeries (PadicComplex p))
    (hf : f ∈ Submodule.span (PadicComplex p) (Set.range (fun j => (g j : PowerSeries _))))
    (hi : Last f r i) :
    ∃ (u : Fin n → (PadicComplex p)[X]) (z : (PadicComplex p)[X]), (z : PowerSeries _) = f ∧
      Last (initial (appendCol u z) : PowerSeries (PadicComplex p)) s k := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hf
  have hz : (lin g c : PowerSeries (PadicComplex p)) = f := by
    rw [lin,← Polynomial.coeToPowerSeries.ringHom_apply,map_sum]
    simpa [PowerSeries.smul_eq_C_mul] using hc
  have h : ∃ j, c j ≠ 0 := by
    by_contra! h0
    have := hi.pos
    simp [← hc,h0,weight] at this
  obtain ⟨j,hj⟩ := h
  let v := Function.update g j (lin g c)
  let σ := Equiv.swap j (Fin.last n)
  have hv : Last (initial v : PowerSeries (PadicComplex p)) s k := by
    rw [show initial v = _ from init_update g c j]
    exact last_constant hs hj hw
  refine ⟨fun a => (v ∘ σ) a.castSucc,lin g c,hz,?_⟩
  have he : appendCol (fun a : Fin n => (v ∘ σ) a.castSucc) (lin g c) = v ∘ σ := by
    funext i
    cases i using Fin.lastCases <;> simp [v,σ]
  rw [he]
  exact last_perm v σ hs hv
end Multiplicity
