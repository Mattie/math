import MeanCost
import Mathlib.LinearAlgebra.Determinant

namespace PiClose

open Set Submodule

variable {ι R K : Type*} [LinearOrder ι] [Fintype R] [DecidableEq R] [Field K]

/-- A full-row minor, using the row type also to index its columns. -/
def selectedMinor (v : ι → R → K) (f : R → ι) : Matrix R R K :=
  fun i j => v (f j) i

theorem IsGreedyBasis.fullRowMinor {v : ι → R → K} {s b : Finset ι}
    (h : IsGreedyBasis (K := K) v s b)
    (hs : columnSpan (K := K) v s = ⊤) :
    ∃ e : R ≃ ↥b, (selectedMinor v (fun r => (e r).val)).det ≠ 0 := by
  classical
  have hc := finrank_columnSpan h.indep
  rw [h.span_eq, hs, finrank_top, Module.finrank_pi] at hc
  let e : R ≃ ↥b := Fintype.equivOfCardEq (by simpa using hc)
  refine ⟨e, ?_⟩
  let A := selectedMinor v (fun r => (e r).val)
  have hli : LinearIndependent K A.col := h.indep.comp e e.injective
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff.mpr hli
  change A.det ≠ 0
  rw [← LinearMap.det_toLin', ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
  exact LinearMap.ker_eq_bot.mpr hinj

end PiClose


