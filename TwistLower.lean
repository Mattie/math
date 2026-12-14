module

public import Common

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n B : ℕ} [Fact p.Prime] {g F : (PadicComplex p)[X]}

theorem bracket_sum (g : (PadicComplex p)[X]) (u : Fin n → (PadicComplex p)[X])
    (c : Fin n → PadicComplex p) :
    bracket g (∑ j, C (c j) * u j) = ∑ j, C (c j) * bracket g (u j) := by
  simp only [bracket,pairW,map_sum,derivative_C_mul,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem residual_lower (hg : gn 1 g = 1) (hf : gn 1 (F-g) < 1)
    (u : Fin n → (PadicComplex p)[X]) (H : ℕ) (J : Fin n → ℕ) :
    ‖minor (fun j => bracket g (u j)) J‖ * ‖(H:PadicComplex p)‖ ≤
      gn 1 (residual (fun j => bracket g (u j)) (twist g F H) J) := by
  let v := fun j => bracket g (u j)
  let a := minor v J
  let c := fun j : Fin n => cofac (appendCol v (twist g F H)) J j.castSucc
  let z := (∑ j, C (c j) * u j) + C a*F
  have h := residue_twist hg hf z (a*H)
  rw [norm_mul] at h
  rw [residual_split]
  change _ ≤ gn 1 ((∑ j, C (c j)*bracket g (u j)) + C a * twist g F H)
  rw [← bracket_sum]
  have he : bracket g (∑ j, C (c j) * u j) + C a*twist g F H =
      X*pairW g z + C (a*H)*(g*F) := by
    unfold twist bracket pairW z
    rw [map_add,derivative_C_mul,map_mul]
    ring
  rw [he];exact h

theorem twist_lower (hg : gn 1 g = 1) (hf : gn 1 (F-g) < 1)
    (u : Fin n → (PadicComplex p)[X]) {H : ℕ} (hH : 0 < H)
    (hu : ∀ i, (bracket g (u i)).natDegree ≤ B) (ht : (twist g F H).natDegree ≤ B) :
    gn 1 (initial (fun j => bracket g (u j))) * ‖(H:PadicComplex p)‖ ≤
      ((B:ℝ)+1)^tri (n+1) * gn 1 (initial (appendCol (fun j => bracket g (u j)) (twist g F H))) := by
  have hp : 0 < ‖(H:PadicComplex p)‖ := norm_pos_iff.mpr (by exact_mod_cast hH.ne')
  rw [← le_div_iff₀ hp]
  apply initial_le_minors _ hu (div_nonneg (mul_nonneg (by positivity) (gn_nonneg one_pos _)) hp.le)
  intro J hJ
  exact (le_div_iff₀ hp).mpr ((residual_lower hg hf u H J).trans (residual_bound _ _ J hJ hu ht))
#print axioms twist_lower
end Multiplicity
