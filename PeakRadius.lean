module

public import RadialLast

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {i j : ℕ}

theorem ep_radial {r : ℝ} (hr : 0 < r) (f : (PadicComplex p)[X]) :
    gn r (ep f) ≤ gn r f := by
  rw [ep,gn_mul hr,gn_X,mul_comm]
  exact radial_der hr _

theorem clear_radial {g f : (PadicComplex p)[X]} {r : ℝ} (hr : 0 < r)
    (N : ℕ) (hg : Last (g:PowerSeries (PadicComplex p)) r i)
    (hf : Last (f:PowerSeries (PadicComplex p)) r j) :
    gn r g * gn r f * ‖(((N+1)*i+j:ℕ):PadicComplex p)‖ ≤
      max (r*gn r (pairW g f)) (‖((N+2:ℕ):PadicComplex p)‖ * (gn r g * gn r f)) := by
  have hp := gn_pos hr (last_ne_poly hg)
  have hl : Last ((g^(N+1)*f:(PadicComplex p)[X]):PowerSeries (PadicComplex p)) r ((N+1)*i+j) := by
    rw [coe_mul,coe_pow];exact (hg.pow hr _).mul hf hr
  have h := gn_index hr (ep (g^(N+1)*f)) ((N+1)*i+j)
  have he := gn_of_last hr hl
  rw [weight,coeff_coe] at he
  rw [ep_coeff,norm_mul,mul_right_comm,← he,gn_mul hr,gn_pow hr,clear_power,gn_mul hr,
    gn_pow hr,pow_succ,mul_assoc,mul_assoc] at h
  rw [mul_assoc]
  apply le_trans (le_of_mul_le_mul_left h (pow_pos hp N))
  apply (gn_add_le hr _ _).trans
  rw [gn_mul hr,gn_X,gn_mul hr,gn_C,gn_mul hr]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ep_radial hr g) (gn_nonneg hr _)) (norm_nonneg _))

theorem peak_radius {r : ℝ} (hr : 0 < r) (g f : (PadicComplex p)[X]) (hg : Last (g:PowerSeries (PadicComplex p)) r i)
    (hf : Last (f:PowerSeries (PadicComplex p)) r j) (hij : i < j) :
    gn r g * gn r f * ‖((j-i:ℕ):PadicComplex p)‖ ≤ r * gn r (pairW g f) := by
  have hd : 0 < ‖((j-i:ℕ):PadicComplex p)‖ :=
    norm_pos_iff.mpr (by exact_mod_cast (show j-i ≠ 0 by omega))
  obtain ⟨N,hN⟩ := tiny_nat p hd
  have hn : ‖((N+2:ℕ):PadicComplex p) * i‖ < ‖((j-i:ℕ):PadicComplex p)‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans_lt hN
  have h := clear_radial hr N hg hf
  have he : (N+1)*i+j = (N+2)*i+(j-i) := by rw [show N+2 = (N+1)+1 by omega,add_mul (N+1) 1 i,one_mul];omega
  rw [he,Nat.cast_add,Nat.cast_mul,dom_add hn] at h
  have h1 : 0 < gn r g := gn_pos hr (by intro h; have := hg.pos; simp [h,weight] at this)
  have h2 : 0 < gn r f := gn_pos hr (by intro h; have := hf.pos; simp [h,weight] at this)
  apply (le_max_iff.mp h).resolve_right
  rw [mul_comm ‖((N+2:ℕ):PadicComplex p)‖]
  exact (mul_lt_mul_of_pos_left hN (mul_pos h1 h2)).not_ge

#print axioms peak_radius
end Multiplicity
