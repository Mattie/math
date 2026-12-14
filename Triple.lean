module

public import Normalized

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p : ℕ} [Fact p.Prime] {r : ℝ}

noncomputable def triple (g h f : (PadicComplex p)[X]) := initial (appendCol ![g,h] f)

theorem triple_eq (g h f : (PadicComplex p)[X]) :
    triple g h f =
      g * (derivative h * derivative (derivative f) - derivative f * derivative (derivative h))
      - h * (derivative g * derivative (derivative f) - derivative f * derivative (derivative g))
      + f * (derivative g * derivative (derivative h) - derivative h * derivative (derivative g)) := by
  have e : appendCol ![g,h] f = ![g,h,f] := by
    funext i;fin_cases i <;> rfl
  rw [triple,e,ordinary_init,Matrix.det_fin_three]
  simp [Function.iterate_succ_apply']
  ring

theorem triple_pair (g h f : (PadicComplex p)[X]) :
    pairW (pairW h g) (pairW h f) = -(h * triple g h f) := by
  rw [triple_eq]
  simp only [pairW,map_sub,derivative_mul]
  ring

theorem triple_adjust (g h f : (PadicComplex p)[X]) (a : PadicComplex p) :
    triple g (h-C a*g) f = triple g h f := by
  rw [triple_eq,triple_eq]
  simp only [map_sub,derivative_C_mul];ring

theorem triple_norm (hr : 0 < r) (g h f : (PadicComplex p)[X]) :
    gn r (triple g h f) * r^3 ≤ gn r g * gn r h * gn r f := by
  have he : tri 3 = 3 := by decide
  have h' := radial_initial hr (appendCol ![g,h] f)
  rw [he,Fin.prod_univ_castSucc,append_high,Fin.prod_univ_two] at h'
  exact h'

theorem pair_norm (hr : 0 < r) (g h : (PadicComplex p)[X]) :
    r*gn r (pairW g h) ≤ gn r g * gn r h := by
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right (gn_sub hr _ _) hr.le).trans
  rw [max_mul_of_nonneg _ _ hr.le,gn_mul hr,gn_mul hr,mul_assoc,mul_assoc]
  exact max_le (mul_le_mul_of_nonneg_left (radial_der hr h) (gn_nonneg hr _))
    ((mul_le_mul_of_nonneg_left (radial_der hr g) (gn_nonneg hr _)).trans (mul_comm _ _).le)
end Multiplicity
