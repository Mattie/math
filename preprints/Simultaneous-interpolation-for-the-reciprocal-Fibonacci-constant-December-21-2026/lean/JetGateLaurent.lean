module

public import JetGateProducts
public import Projective

@[expose] public section

open Polynomial
open scoped BigOperators

namespace FibFrame.Gates

open Packed Thin

variable {K : Type*} [NormedField K]

theorem gateRow_scale_matrix (M : Block K) (k : K) : gateRow (M.scale k) = k • gateRow M := by
  apply LinearMap.ext
  intro u
  apply Prod.ext <;> simp only [gateRow, Block.scale, jetMatrixAction, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem gate_eval_from_field (σ : GoldenField →+* K) (z : K) :
    primitiveMatrix.map (eval₂RingHom (σ.comp goldenOrderIncl) z) =
      T.map (eval₂RingHom σ z) := by
  have h (p : O[X]) : p.eval₂ (σ.comp goldenOrderIncl) z = (p.map goldenOrderIncl).eval₂ σ z :=
    (Polynomial.eval₂_map goldenOrderIncl σ z).symm
  exact Block.ext_parts (h _) (h _) (h _) (h _)

theorem reverseT_eval₂ (σ : GoldenField →+* K) (z : K) (hz : z ≠ 0) :
    (reverseT.map (eval₂RingHom σ z⁻¹)).scale (z^578) =
      T.map (eval₂RingHom σ z) := by
  let : Invertible z := invertibleOfNonzero hz
  have h {p : GoldenField[X]} (hp : p.natDegree ≤ 578) :
      z^578 * (p.reflect 578).eval₂ σ z⁻¹ = p.eval₂ σ z := by
    rw [mul_comm, ← invOf_eq_inv]
    exact eval₂_reflect_mul_pow σ z 578 p hp
  exact Block.ext_parts (h (degree_a.trans (by decide))) (h (degree_b.trans (by decide)))
    (h (degree_c.trans (by decide))) (h degree_d)

theorem forward_gate_factor_reflect (σ : GoldenField →+* K) (z : K) (hz : z ≠ 0) :
    (z⁻¹)^289 • gateRow (primitiveMatrix.map (eval₂RingHom (σ.comp goldenOrderIncl) z)) =
      z^289 • gateRow (reverseT.map (eval₂RingHom σ z⁻¹)) := by
  rw [gate_eval_from_field, ← reverseT_eval₂ σ z hz, gateRow_scale_matrix, smul_smul]
  have he : (z⁻¹)^289*z^578 = z^289 := by
    rw [show 578 = 289+289 by decide, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, one_mul]
  rw [he]

theorem reverse_gate_laurent (f : O →+* K) (x : K) (n : ℕ) (u : K × K) :
    (∏ j ∈ Finset.range n, (jetPoint (f t) x j)⁻¹^289) •
      gateRow ((U false n).map (eval₂RingHom f x)) u =
      jetIterate (fun i => (jetPoint (f t) x i)⁻¹^289 •
        gateRow (primitiveMatrix.map (eval₂RingHom f (jetPoint (f t) x i))).adj)
        0 n u := by
  rw [jetIterate_scaled, reverse_gate_row]
  simp only [jetPoint, pow_zero, one_mul, Nat.zero_add]

theorem forward_gate_laurent (σ : GoldenField →+* K) (x : K) (n : ℕ) (u : K × K)
    (hx : x ≠ 0) (hq : (σ.comp goldenOrderIncl) t ≠ 0) :
    let f := σ.comp goldenOrderIncl
    let z (i : ℕ) := jetPoint (f t)⁻¹ x (i+1)
    (∏ i ∈ Finset.range n, (z i)⁻¹^289) • gateRow ((U true n).map (eval₂RingHom f x)) u =
      jetIterate (fun i => (z i)^289 • gateRow (reverseT.map (eval₂RingHom σ (z i)⁻¹))) 0 n u := by
  let f := σ.comp goldenOrderIncl
  let z (i : ℕ) := jetPoint (f t)⁻¹ x (i+1)
  have hx0 : jetPoint (f t)⁻¹ x 0 = x := by simp [jetPoint]
  have he := forward_gate_row f x hq 0 n u
  rw [hx0] at he
  change (∏ i ∈ Finset.range n, (z i)⁻¹^289) • gateRow ((U true n).map (eval₂RingHom f x)) u = _
  rw [← he]
  have hs :=
    jetIterate_scaled (fun j => gateRow (primitiveMatrix.map (eval₂RingHom f (z j))))
      (fun j => (z j)⁻¹^289) 0 n u
  simp only [Nat.zero_add] at hs
  rw [← hs]
  congr 1
  apply jetIterate_congr_steps
  intro i _ _
  have hzi : z i ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero hq)) hx
  exact forward_gate_factor_reflect σ (z i) hzi

end FibFrame.Gates
