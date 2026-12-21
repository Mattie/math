module

public import DetSupport
public import Sizes

@[expose] public section

set_option autoImplicit false
open MeasureScout Thin Polynomial
open scoped goldenRatio
noncomputable section
namespace FibFrame.Packed

def atX (x : GoldenField) (M : Block GoldenField[X]) := M.map (evalRingHom x)
def evalAt (σ : GoldenField →+* ℝ) (x : GoldenField) (M : Block GoldenField[X]) :=
  (atX x M).map σ

def V (n : ℕ) (u v : ℚ) := column GoldenField (2*n) u v
def shiftCost (n : ℕ) : GoldenField :=
  goldenX n^309 * (5:GoldenField)^8 * (ratio (2*n):GoldenField)
def remScale (n : ℕ) : GoldenField := (inclPoly scalar.poly).eval (goldenX n)

theorem cost_ne (n : ℕ) : shiftCost n ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (goldenX_nonzero n))
    (pow_ne_zero _ (by norm_num))) ?_
  exact_mod_cast ratio_ne (2*n)

theorem point_eq_X (n : ℕ) : point goldenAlpha (2*n) = goldenX n := by
  rw [point,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rfl

theorem transfer_scaled (n : ℕ) (u v : ℚ) :
    remScale n • (atX (goldenX n) T).act (V n u v) =
      shiftCost n • V (n+1) u v := by
  have he := represents_rawT (goldenX n) (goldenX_nonzero n)
  rw [rawT_factor,Block.map_scale] at he
  change ((atX (goldenX n) T).scale (remScale n)) = _ at he
  rw [← Block.act_scale,he,Block.act_scale,← point_eq_X,V,chart_stride goldenAlpha_sq _
    (dvd_mul_right 2 n),point_eq_X,← mul_smul,shiftCost, V,mul_add 2 n 1,mul_one]
  push_cast
  rfl

theorem rem_ne (n : ℕ) : remScale n ≠ 0 := by
  intro h
  have he := transfer_scaled n 1 0
  rw [h,zero_smul] at he
  have hz := (smul_eq_zero.mp he.symm).resolve_left (cost_ne n)
  have hn : rowDet (V (n+1) 1 0) (V (n+1) 0 (-1)) ≠ 0 := column_wr _
  rw [hz] at hn
  simp [rowDet] at hn

def factorT (n : ℕ) := shiftCost n / remScale n
theorem factor_ne (n : ℕ) : factorT n ≠ 0 := div_ne_zero (cost_ne n) (rem_ne n)

theorem transfer_T (n : ℕ) (u v : ℚ) :
    (atX (goldenX n) T).act (V n u v) = factorT n • V (n+1) u v := by
  rw [factorT,div_eq_inv_mul,mul_smul,← transfer_scaled n,inv_smul_smul₀ (rem_ne n)]

theorem det_action {K : Type*} [CommRing K] (M : Block K) (a b : K × K) :
    rowDet (M.act a) (M.act b) = M.det * rowDet a b := by
  simp only [Block.act,Block.det,rowDet]
  ring

theorem det_sample (n : ℕ) : (atX (goldenX n) T).det ≠ 0 := by
  have ht := det_action (atX (goldenX n) T) (V n 1 0) (V n 0 (-1))
  rw [transfer_T,transfer_T, show ∀ (k : GoldenField) (a b : GoldenField × GoldenField),
    rowDet (k • a) (k • b) = k^2 * rowDet a b from fun k a b => by
      simp only [rowDet,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring] at ht
  exact left_ne_zero_of_mul (ht.symm.trans_ne
    (mul_ne_zero (pow_ne_zero _ (factor_ne n)) (column_wr (2*(n+1)))))

theorem reverse_eval (z : GoldenField) (hz : z ≠ 0) :
    (atX z⁻¹ reverseT).scale (z^578) = atX z T := by
  let : Invertible z := invertibleOfNonzero hz
  have h {p : GoldenField[X]} (hp : p.natDegree ≤ 578) :
      z^578 * (p.reflect 578).eval z⁻¹ = p.eval z := by
    rw [mul_comm, ← invOf_eq_inv]
    exact eval₂_reflect_mul_pow (RingHom.id GoldenField) z 578 p hp
  exact Block.ext_parts (h (degree_a.trans (by decide))) (h (degree_b.trans (by decide)))
    (h (degree_c.trans (by decide))) (h degree_d)

end FibFrame.Packed
