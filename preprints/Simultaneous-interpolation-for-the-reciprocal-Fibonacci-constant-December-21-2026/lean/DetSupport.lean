module

public import Support

@[expose] public section

/- The determinant is small at both ends. The common factor contributes
twelve degrees but has nonzero constant term. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
open Thin Polynomial
namespace FibFrame.Packed

def uQ : GoldenField := goldenOrderIncl q
def cutPoly : GoldenField[X] := inclPoly common.poly

theorem uQ_ne : uQ ≠ 0 := by
  rw [uQ,incl_q]
  exact inv_ne_zero (tau_ne goldenAlpha_sq)

theorem cut_eq : cutPoly = (X^4-C uQ)*(X^4-C (uQ^3))*(X^2+C uQ)*(X^2+C (uQ^2)) := by
  simp only [cutPoly,common,Code.poly_add,Code.poly_sub,Code.poly_mul,Code.poly_const,
    Code.poly_term,map_add,map_sub,map_mul,map_pow,incl_X,incl_C,uQ]

theorem cut_at_zero : cutPoly.eval 0 ≠ 0 := by
  rw [cut_eq]
  simp [uQ_ne]

theorem cut_ne : cutPoly ≠ 0 := by
  intro h
  have hh := cut_at_zero
  rw [h,eval_zero] at hh
  exact hh rfl

theorem degree_cut : cutPoly.natDegree = 12 := by
  rw [cut_eq]
  have ha (z : GoldenField) : (X^4-C z).natDegree = 4 := natDegree_X_pow_sub_C _
  have hb (z : GoldenField) : (X^2+C z).natDegree = 2 := natDegree_X_pow_add_C
  have hna (z : GoldenField) : X^4-C z ≠ 0 := by
    intro hz
    have h := ha z
    rw [hz,natDegree_zero] at h
    contradiction
  have hnb (z : GoldenField) : X^2+C z ≠ 0 := by
    intro hz
    have h := hb z
    rw [hz,natDegree_zero] at h
    contradiction
  rw [natDegree_mul (mul_ne_zero (mul_ne_zero (hna _) (hna _)) (hnb _)) (hnb _),
    natDegree_mul (mul_ne_zero (hna _) (hna _)) (hnb _),natDegree_mul (hna _) (hna _),
    ha,ha,hb,hb]

theorem det_certificate : cutPoly^2 * T.det = inclPoly primitiveProduct.poly := by
  have h := congrArg inclPoly primitive_det
  rw [map_mul,map_pow,Block.map_det] at h
  exact h

theorem det_trailing : X^389 ∣ T.det := by
  have hco : IsCoprime X cutPoly := by
    simpa only [C_0,sub_zero] using isCoprime_X_sub_C_of_eval_ne_zero cut_at_zero
  apply (show IsCoprime (X^389) (cutPoly^2) from hco.pow_left.pow_right).dvd_of_dvd_mul_left
  rw [det_certificate,primitiveProduct,Code.poly_mul,Code.poly_mul,Code.poly_mul,
    Code.poly_term,map_mul,map_mul,map_mul,map_pow,incl_X]
  exact ((dvd_mul_right _ _).mul_right _).mul_right _

theorem det_degree : T.det.natDegree ≤ 767 := by
  by_cases ht : T.det = 0
  · simp [ht]
  have hd : (inclPoly primitiveProduct.poly).natDegree ≤ 791 :=
    degree_code primitiveProduct (by decide +kernel)
  rw [← det_certificate, natDegree_mul (pow_ne_zero _ cut_ne) ht,natDegree_pow, degree_cut] at hd
  omega

def reverseT : Block GoldenField[X] :=
  ⟨T.a.reflect 578,T.b.reflect 578,T.c.reflect 578,T.d.reflect 578⟩

theorem reverse_det : reverseT.det = T.det.reflect 1156 := by
  have ha : T.a.natDegree ≤ 578 := degree_a.trans (by decide)
  have hb : T.b.natDegree ≤ 578 := degree_b.trans (by decide)
  have hc : T.c.natDegree ≤ 578 := degree_c.trans (by decide)
  simp only [Block.det,reverseT,show 1156=578+578 by decide,reflect_sub,
    reflect_mul _ _ ha degree_d,reflect_mul _ _ hb hc]

theorem det_reverse_trailing : X^389 ∣ reverseT.det := by
  rw [reverse_det]
  exact reflected_dvd (Nat.add_le_add_right det_degree 389)

end FibFrame.Packed
