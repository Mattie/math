module

public import Member
public import Dilate
public import Truncate

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n m k i : ℕ} [Fact p.Prime] {r s α : ℝ}

theorem normalize (u : Fin (n+1) → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s)
    (hi : Last (f : PowerSeries (PadicComplex p)) r i) (hm : m ≤ i)
    (hw : Last (initial (appendCol u f) : PowerSeries (PadicComplex p)) s k) :
    Normal p n m k r s := by
  obtain ⟨t,_,ht⟩ := poly_last one_pos (last_ne_poly hi)
  have hmt := hm.trans (hi.mono ht hr hr1)
  have he := gn_of_last one_pos ht
  rw [weight,coeff_coe,one_pow,mul_one] at he
  have ha := norm_pos_iff.mp (he ▸ gn_pos one_pos (last_ne_poly hi) : 0 < ‖f.coeff t‖)
  let a := (f.coeff t)⁻¹
  let z := C a*f
  have hz : z.coeff t = 1 := by rw [show z = C a*f from rfl,coeff_C_mul];exact inv_mul_cancel₀ ha
  have hn : gn 1 z = 1 := by
    rw [show z = C a*f from rfl,gn_mul one_pos,gn_C,he]
    exact (norm_mul _ _).symm.trans (by rw [show a*f.coeff t = 1 from inv_mul_cancel₀ ha,norm_one])
  have hw' : Last (initial (appendCol u z) : PowerSeries (PadicComplex p)) s k := by
    have e := mix_init (appendCol u f) (extendLow 1 (fun _ => 0) a)
    rw [extend_mix,extend_det,Matrix.det_one,mul_one] at e
    have hmix : mix u 1 = u := by funext i;simp [mix,lin,Matrix.one_apply]
    simp only [hmix,map_zero,zero_mul,add_zero] at e
    rw [show initial (appendCol u z) = _ from e]
    exact last_constant hs (inv_ne_zero ha) hw
  obtain ⟨v,hv,hv'⟩ := vanish u z hz hw'
  obtain ⟨g,J,hp,hg,hgt,hwg⟩ := frame v z hs hv hv'
  exact ⟨g,z,J,t,i,hp,hg,hn,hgt,hz,hmt,last_constant hr (inv_ne_zero ha) hi,hm,hwg⟩

theorem polynomial_normal (z : PadicComplex p) (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s)
    (hz : ‖z‖*r = 1) (hz' : ‖z‖*s = (p:ℝ)^α)
    (hk : k ∈ polynomialCounts p (n+2) α m) :
    Normal p n m k r s := by
  obtain ⟨P,hP,f,hf,i,hm,hi⟩ := hk
  rw [← initial_wr] at hP
  have h0 : z ≠ 0 := by intro h;simp [h] at hz
  obtain ⟨u,v,hv,hw⟩ := choose_member P (hz' ▸ mul_pos (norm_pos_iff.mpr h0) hs :
    0 < (p:ℝ)^α) hP f hf hi
  rw [← hv,← hz] at hi
  rw [← hz'] at hw
  apply normalize (fun j => dil z (u j)) (dil z v) hr hr1 hs (dil_last z hi) hm
  have he : appendCol (fun j => dil z (u j)) (dil z v) = fun j => dil z (appendCol u v j) := by
    funext j; cases j using Fin.lastCases <;> simp
  rw [he,init_dil]
  exact last_constant hs (pow_ne_zero _ h0) (dil_last z hw)
#print axioms polynomial_normal
end Multiplicity
