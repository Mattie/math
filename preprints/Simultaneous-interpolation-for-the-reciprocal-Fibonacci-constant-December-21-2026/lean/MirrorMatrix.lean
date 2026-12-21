module

public import MirrorOrbit

@[expose] public section

/- Proportionality along the orbit gives a polynomial multiplier by the
diagonal Bézout identity. The sharp last degree forces it to be constant. -/
set_option autoImplicit false
noncomputable section
open Thin Polynomial
namespace FibFrame.Packed

theorem matrix_polynomial_ext {K : Type*} [Field K] {x : ℕ → K} (hx : Function.Injective x)
    {A B : Block K[X]} (h : ∀ i, A.map (evalRingHom (x i)) = B.map (evalRingHom (x i))) :
    A = B := by
  have he {p q : K[X]} (h : ∀ i, p.eval (x i) = q.eval (x i)) : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact (Set.infinite_range_of_injective hx).mono (by rintro _ ⟨i,rfl⟩;exact h i)
  exact Block.ext_parts (he (fun i => congrArg Block.a (h i)))
    (he (fun i => congrArg Block.b (h i))) (he (fun i => congrArg Block.c (h i)))
    (he (fun i => congrArg Block.d (h i)))

theorem constant_multiple {K : Type*} [Field K] {x : ℕ → K} (hx : Function.Injective x)
    {A B : Block K[X]} (hc : IsCoprime A.a A.d)
    (hd : B.d.natDegree ≤ A.d.natDegree) (hne : A.d ≠ 0)
    (h : ∀ i, ∃ r : K, r ≠ 0 ∧ B.map (evalRingHom (x i)) = (A.map (evalRingHom (x i))).scale r) :
    ∃ r : K, r ≠ 0 ∧ B = A.scale (C r) := by
  obtain ⟨a,b,hab⟩ := hc
  let p := a*B.a + b*B.d
  have hp (i : ℕ) : p.eval (x i) ≠ 0 ∧
      B.map (evalRingHom (x i)) = (A.map (evalRingHom (x i))).scale (p.eval (x i)) := by
    obtain ⟨r,hr,hM⟩ := h i
    have ha : B.a.eval (x i) = r * A.a.eval (x i) := congrArg Block.a hM
    have hb : B.d.eval (x i) = r * A.d.eval (x i) := congrArg Block.d hM
    have h₀ := congrArg (eval (x i)) hab
    simp only [eval_add,eval_mul,eval_one] at h₀
    have he : p.eval (x i) = r := by
      simp only [p,eval_add,eval_mul,ha,hb]
      linear_combination r*h₀
    rw [he]
    exact ⟨hr,hM⟩
  have he : B = A.scale p := by
    apply matrix_polynomial_ext hx
    intro i
    rw [Block.map_scale]
    exact (hp i).2
  have hp' : p ≠ 0 := fun hz => (hp 0).1 (by rw [hz,eval_zero])
  have hdegree : (p * A.d).natDegree ≤ A.d.natDegree := by rw [he] at hd; exact hd
  rw [natDegree_mul hp' hne] at hdegree
  have hC := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
  exact ⟨_,fun hz => hp' (hC.trans (by rw [hz,C_0])),he.trans (congrArg (fun z => A.scale z) hC)⟩

theorem mirror_constant : ∃ r : GoldenField, r ≠ 0 ∧ reflectedConjugate = T.scale (C r) := by
  have hd : T.d.natDegree = 578 := degree_D_map goldenOrderIncl
  have hl : reflectedConjugate.d.natDegree ≤ T.d.natDegree := by
    change ((T.d.reflect 578).map conjugate).natDegree ≤ _
    exact natDegree_map_le.trans (natDegree_reflect_le.trans (max_le hd.ge le_rfl))
  exact constant_multiple Gates.test_inj diagonal_coprime hl
    (fun hz => by rw [hz,natDegree_zero] at hd; contradiction) mirrored_factor

def mirrorRatio := mirror_constant.choose
theorem mirrorRatio_ne : mirrorRatio ≠ 0 := mirror_constant.choose_spec.1
theorem mirror_matrix : reverseT.map conjugatePoly = T.scale (C mirrorRatio) :=
  mirror_constant.choose_spec.2

def reflectBlock {K : Type*} [CommRing K] (N : ℕ) (M : Block K[X]) : Block K[X] :=
  ⟨M.a.reflect N,M.b.reflect N,M.c.reflect N,M.d.reflect N⟩

theorem flip_twice {K : Type*} [CommRing K] (N : ℕ) (M : Block K[X])
    (f : K →+* K) : reflectBlock N ((reflectBlock N M).map (mapRingHom f)) =
      M.map (mapRingHom f) := by
  apply Block.ext_parts <;> simp [reflectBlock,Block.map,reflect_map]

theorem flip_scale {K : Type*} [CommRing K] (N : ℕ) (M : Block K[X]) (r : K) :
    reflectBlock N (M.scale (C r)) = (reflectBlock N M).scale (C r) := by
  apply Block.ext_parts <;> simp [reflectBlock,Block.scale,reflect_C_mul]

theorem mirror_matrix' : T.map conjugatePoly = reverseT.scale (C mirrorRatio) := by
  have hh := congrArg (reflectBlock 578) mirror_matrix
  exact (flip_twice 578 T conjugate).symm.trans (hh.trans (flip_scale 578 T mirrorRatio))

end FibFrame.Packed
