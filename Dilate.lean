module

public import Frame

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n k : ℕ} [Fact p.Prime] {s : ℝ}
noncomputable section

def dil (z : PadicComplex p) : (PadicComplex p)[X] →+* (PadicComplex p)[X] :=
  (aeval (C z * X)).toRingHom

@[simp] theorem dil_C (z a : PadicComplex p) : dil z (C a) = C a := by simp [dil]
theorem dil_comp (z : PadicComplex p) (f : (PadicComplex p)[X]) :
    dil z f = f.comp (C z * X) := by simp [dil,aeval_def,comp]

theorem dil_ps (z : PadicComplex p) (f : (PadicComplex p)[X]) :
    (dil z f : PowerSeries (PadicComplex p)) = PowerSeries.rescale z (f : PowerSeries _) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf,hg]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial]
    have he : PowerSeries.rescale z (PowerSeries.C a) = PowerSeries.C a := by
      ext j
      cases j <;> simp [PowerSeries.coeff_rescale,PowerSeries.coeff_C]
    simp [dil,PowerSeries.rescale_X,he]

theorem dil_last {f : (PadicComplex p)[X]} (z : PadicComplex p)
    (h : Last (f : PowerSeries (PadicComplex p)) (‖z‖*s) k) :
    Last (dil z f : PowerSeries (PadicComplex p)) s k := by
  have he (i : ℕ) : weight (dil z f : PowerSeries (PadicComplex p)) s i =
      weight (f : PowerSeries (PadicComplex p)) (‖z‖*s) i := by
    rw [weight,dil_ps,PowerSeries.coeff_rescale,norm_mul,norm_pow,weight,mul_pow];ring
  exact ⟨by rw [he]; exact h.pos,fun j => by rw [he,he];exact h.le j,
    fun j hj => by rw [he,he];exact h.strict j hj⟩

theorem der_dil (z : PadicComplex p) (f : (PadicComplex p)[X]) (i : ℕ) :
    derivative^[i] (dil z f) = C (z^i) * dil z (derivative^[i] f) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,derivative_C_mul,Function.iterate_succ_apply',
      dil_comp,derivative_comp,dil_comp,derivative_C_mul,derivative_X,mul_one,pow_succ,map_mul]
    ring

theorem init_dil (z : PadicComplex p) (g : Fin n → (PadicComplex p)[X]) :
    initial (fun i => dil z (g i)) = C (z^tri n) * dil z (initial g) := by
  let A := Matrix.of fun i j : Fin n => derivative^[i.val] (g j)
  rw [ordinary_init,ordinary_init,RingHom.map_det]
  simp_rw [der_dil]
  change (Matrix.of fun i j : Fin n => C (z^i.val) * (dil z).mapMatrix A i j).det = _
  rw [Matrix.det_mul_column (fun i : Fin n => C (z^i.val)) ((dil z).mapMatrix A),
    ← map_prod,Finset.prod_pow_eq_pow_sum]
  rfl
end
end Multiplicity
