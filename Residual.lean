module

public import Wedge

@[expose] public section

namespace Multiplicity
open Polynomial
variable {K : Type*} [Field K] {n : ℕ}
noncomputable section

def cofac (F : Fin (n+1) → K[X]) (J : Fin n → ℕ) (j : Fin (n+1)) :=
  (-1:K)^(n+j.val) * minor (fun i => F (j.succAbove i)) J

def residual (g : Fin n → K[X]) (f : K[X]) (J : Fin n → ℕ) :=
  ∑ j, C (cofac (appendCol g f) J j) * appendCol g f j

theorem cofac_last (g : Fin n → K[X]) (f : K[X]) (J : Fin n → ℕ) :
    cofac (appendCol g f) J (Fin.last n) = minor g J := by
  simp [cofac,← two_mul,pow_mul]

theorem residual_split (g : Fin n → K[X]) (f : K[X]) (J : Fin n → ℕ) :
    residual g f J = (∑ j : Fin n, C (cofac (appendCol g f) J j.castSucc) * g j) +
      C (minor g J) * f := by
  rw [residual, Fin.sum_univ_castSucc]
  simp only [append_high,append_low,cofac_last]

theorem coeff_residual (g : Fin n → K[X]) (f : K[X]) (J : Fin n → ℕ) (i : ℕ) :
    (residual g f J).coeff i = minor (appendCol g f) (appendCol J i) := by
  let F := appendCol g f
  let M := Matrix.of fun a b => (F b).coeff (appendCol J i a)
  have h (j : Fin (n+1)) :
      (M.submatrix (Fin.last n).succAbove j.succAbove).det =
        minor (fun a => F (j.succAbove a)) J := by
    unfold minor
    congr 1
    ext a b
    simp [M]
  change _ = M.det
  rw [Matrix.det_succ_row M (Fin.last n), residual,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [h,coeff_C_mul]
  simp [M,cofac,F,mul_right_comm]
end

variable {p B : ℕ} [Fact p.Prime]

theorem residual_bound (g : Fin n → (PadicComplex p)[X]) (f : (PadicComplex p)[X])
    (J : Fin n → ℕ) (hJ : ∀ i, J i ≤ B)
    (hg : ∀ i, (g i).natDegree ≤ B) (hf : f.natDegree ≤ B) :
    gn 1 (residual g f J) ≤ ((B:ℝ)+1)^tri (n+1) * gn 1 (initial (appendCol g f)) := by
  obtain ⟨i,h⟩ := (residual g f J).exists_eq_gaussNorm (NormedField.toAbsoluteValue _) 1
  rw [gn,h,one_pow,mul_one]
  change ‖(residual g f J).coeff i‖ ≤ _
  by_cases hi : i ≤ B
  · rw [coeff_residual]
    have hu (a : Fin (n+1)) : appendCol J i a ≤ B := by
      cases a using Fin.lastCases <;> simp [hi,hJ]
    simpa only [minor,one_pow,mul_one] using polynomial_minor one_pos (appendCol g f)
      (appendCol J i) B hu
  have hz (j : Fin (n+1)) : (appendCol g f j).coeff i = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    cases j using Fin.lastCases with
    | last => rw [append_high];omega
    | cast j => rw [append_low];have := hg j;omega
  simp only [residual,finsetSum_coeff,coeff_C_mul,hz,mul_zero,Finset.sum_const_zero,norm_zero]
  exact mul_nonneg (by positivity) (gn_nonneg one_pos _)

end Multiplicity
