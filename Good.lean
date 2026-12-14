module

public import Reduce
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Multiplicity
open Polynomial
noncomputable section
variable {p n M : ℕ} [Fact p.Prime] {r s : ℝ}

def Good (r s : ℝ) (M : ℕ) (F : Fin n → PowerSeries (PadicComplex p)[X]) :=
  MinorBound r s F M ((((M:ℝ)+1)*s)^tri n * gn r (lead F))

theorem Good.multiply {F : Fin n → PowerSeries (PadicComplex p)[X]} (hr : 0 < r)
    (hs : 0 < s) (G : PowerSeries (PadicComplex p)[X]) (h0 : PowerSeries.coeff 0 G = 1)
    (hg : ∀ i, jw r s G i ≤ 1) (hF : Good r s M F) :
    Good r s M (fun i => G * F i) := by
  unfold Good at *
  rw [lead_unit F G h0]
  exact hF.unit_mul hr hs G hg (mul_nonneg (by positivity) (gn_nonneg hr _))

theorem Good.step {F : Fin (n+1) → PowerSeries (PadicComplex p)[X]}
    {g : (PadicComplex p)[X]} (hr : 0 < r) (hs : 0 < s) (hF : F 0 = PowerSeries.C g)
    (hd : Good r s M (tailDer F)) : Good r s M F := by
  unfold Good at *
  rw [lead_const_col hF, gn_mul hr, tri_succ, pow_add, mul_pow _ _ n]
  convert hd.from_tail hr hs hF (mul_nonneg (by positivity) (gn_nonneg hr _)) using 1
  ring

def initial (f : Fin n → (PadicComplex p)[X]) :=
  (∏ i : Fin n, (i.val.factorial : (PadicComplex p)[X])) *
    Matrix.det (Matrix.of fun (i j : Fin n) => hasseDeriv i.val (f j))

def PolyClaim (r : ℝ) (M : ℕ) (f : Fin n → (PadicComplex p)[X]) :=
  ∀ J : Fin n → ℕ, (∀ i, J i ≤ M) →
    gn r (Matrix.det (Matrix.of fun i j => hasseDeriv (J i) (f j))) * r^(∑ i, J i) ≤
      (((M:ℝ)+1)*r)^tri n * gn r (initial f)

theorem good_jet {g : (PadicComplex p)[X]} (hr : 0 < r)
    (he : gn r g * s = r) (f : Fin n → (PadicComplex p)[X]) :
    Good r s M (fun j => jet g (f j)) ↔ PolyClaim r M f := by
  have e : (((M:ℝ)+1)*s)^tri n * gn r (lead (fun j => jet g (f j))) =
      (((M:ℝ)+1)*r)^tri n * gn r (initial f) := by
    rw [lead, initial, gn_mul hr, gn_mul hr, mul_pow, mul_pow]
    have hh := minor_jet hr he f Fin.val
    unfold tri
    linear_combination ((M:ℝ)+1)^(∑ i : Fin n, i.val) *
      gn r (∏ i : Fin n, (i.val.factorial : (PadicComplex p)[X])) * hh
  unfold Good MinorBound PolyClaim
  simp only [minor_jet hr he f, e]

end
end Multiplicity
