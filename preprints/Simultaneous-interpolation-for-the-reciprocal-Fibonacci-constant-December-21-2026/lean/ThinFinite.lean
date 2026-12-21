module

public import ThinPrimitive
public import ThinTestPoint

@[expose] public section

open Function Polynomial
open scoped BigOperators

namespace Thin

variable {K : Type*} [Field K]

set_option maxHeartbeats 500000 in
/-- A retained modulus divides the shifted determinant when its
primitive column is transported to the successor column modulo that
modulus. The scalar is allowed to vanish in the quotient. -/
theorem dvd_transfer_det_of_column {c : K} {A : K[X] × K[X]}
    {G G' u v u' v' s t₀₀ t₀₁ t₁₀ t₁₁ : K[X]}
    (hPrimitive : PrimitiveMod G u v)
    (hA : G ∣ contract A u v) (hA' : G' ∣ contract A u' v')
    (hshift : G ∣ G'.comp (C c * X))
    (h₀ : G ∣ t₀₀*u + t₀₁*v - s*(u'.comp (C c * X)))
    (h₁ : G ∣ t₁₀*u + t₁₁*v - s*(v'.comp (C c * X))) :
    G ∣ rowDet A (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A) := by
  let arg := C c * X
  have hnext : G ∣ contract (A.1.comp arg, A.2.comp arg) (u'.comp arg) (v'.comp arg) := by
    obtain ⟨q, hq⟩ := hA'
    have hm : G'.comp arg ∣ (contract A u' v').comp arg :=
      ⟨q.comp arg, by rw [hq, mul_comp]⟩
    have hg : G ∣ G'.comp arg := hshift
    simpa only [contract, add_comp, mul_comp] using hg.trans hm
  have hs := dvd_add (hnext.mul_left s)
    (dvd_add (h₀.mul_left (A.1.comp arg)) (h₁.mul_left (A.2.comp arg)))
  have hB : G ∣ contract (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A) u v := by
    convert hs using 1
    simp only [arg, transferRow, contract]
    ring
  exact dvd_rowDet_of_primitive (A := A) (B := transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A) hPrimitive hA hB

/-- Combine independently transported moduli into the finite divisor
used in the degree count. The data specify which moduli survive the
shift and which finite constraint is their successor. -/
theorem retained_transfer_divisor {ι : Type*}
    (survive : Finset ι) (next : ι → ι) (G u v s : ι → K[X])
    {c : K} {J : ℕ} {A : K[X] × K[X]} {t₀₀ t₀₁ t₁₀ t₁₁ : K[X]}
    (hM : ∀ i, (G i).Monic) (hG : Pairwise (IsCoprime on G))
    (hG0 : ∀ i ∈ survive, (G i).eval 0 ≠ 0)
    (hPrimitive : ∀ i, PrimitiveMod (G i) (u i) (v i))
    (hA : ∀ i, G i ∣ contract A (u i) (v i))
    (hshift : ∀ i ∈ survive, G i ∣ (G (next i)).comp (C c * X))
    (h₀ : ∀ i ∈ survive,
      G i ∣ t₀₀*u i + t₀₁*v i - s i*((u (next i)).comp (C c * X)))
    (h₁ : ∀ i ∈ survive,
      G i ∣ t₁₀*u i + t₁₁*v i - s i*((v (next i)).comp (C c * X))) :
    ∃ R : K[X], R ∣ rowDet A (transferRow c t₀₀ t₀₁ t₁₀ t₁₁ A) ∧
      IsCoprime R (X^J) ∧ R.natDegree = ∑ i ∈ survive, (G i).natDegree := by
  refine ⟨∏ i ∈ survive, G i, ?_, ?_, ?_⟩
  · refine Finset.prod_dvd_of_coprime (hG.set_pairwise _) fun i hi => ?_
    exact dvd_transfer_det_of_column (c := c) (A := A)
      (hPrimitive i) (hA i) (hA (next i)) (hshift i hi) (h₀ i hi) (h₁ i hi)
  · apply IsCoprime.prod_left
    intro i hi
    have he : IsCoprime (X : K[X]) (G i) := by
      simpa only [C_0, sub_zero] using isCoprime_X_sub_C_of_eval_ne_zero (hG0 i hi)
    exact he.symm.pow_right
  · exact natDegree_prod_of_monic survive G fun i _ => hM i

end Thin
