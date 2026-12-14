module

public import Bracket

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n B H : ℕ} [Fact p.Prime] {u : Fin (n+1) → (PadicComplex p)[X]}
  {f : (PadicComplex p)[X]} {L : ℝ}

noncomputable def penalty (n B : ℕ) : ℝ := ((↑B:ℝ)+1)^tri n

theorem penalty_one (n B : ℕ) : 1 ≤ penalty n B :=
  one_le_pow₀ (by simp)

theorem penalty_pos (n B : ℕ) : 0 < penalty n B := one_pos.trans_le (penalty_one n B)

theorem large_shift (hH : 0 < H) (h₀ : gn 1 (u 0) = 1) (hu : ∀ i, gn 1 (u i) ≤ 1)
    (hf : gn 1 f = 1) (hd : ∀ i, (u i).natDegree ≤ B) (hdf : f.natDegree ≤ B)
    (hL : 1 ≤ L) (hA : 1 ≤ L * gn 1 (initial u))
    (he : gn 1 (f-u 0) ≤ L * ‖(H:PadicComplex p)‖)
    (htiny : penalty (n+1) (2*B+1) * L * (L * ‖(H:PadicComplex p)‖) < 1) :
    ‖(H:PadicComplex p)‖ ≤ penalty (n+1) (2*B+1) * L *
      gn 1 (initial (appendCol u (X^H*f))) := by
  let C := penalty (n+1) (2*B+1)
  let a := ‖(H:PadicComplex p)‖
  let w := gn 1 (initial (appendCol u (X^H*f)))
  have ha : 0 < a := norm_pos_iff.mpr (by exact_mod_cast hH.ne')
  have hc : 1 ≤ C := penalty_one _ _
  have hcl := one_le_mul_of_one_le_of_one_le hc hL
  have hL0 := one_pos.trans_le hL
  have hsmall : L*a < 1 :=
    (le_mul_of_one_le_left (mul_pos hL0 ha).le hcl).trans_lt htiny
  have hb (i : Fin n) : gn 1 (reduced u i) ≤ 1 := by
    apply (bracket_norm _ _).trans
    rw [h₀,one_mul];exact hu _
  have hdeg (i : Fin n) : (reduced u i).natDegree ≤ 2*B+1 :=
    bracket_deg (hd 0) (hd _)
  have h := twist_lower h₀ (he.trans_lt hsmall) (fun i : Fin n => u i.succ) hH hdeg
    (twist_deg (hd 0) hdf H)
  change gn 1 (initial (reduced u)) * a ≤ C * gn 1 (initial (appendCol (reduced u) (twist (u 0) f H))) at h
  rw [reduced_norm h₀] at h
  have hu' := shifted_le (reduced u) (twist (u 0) f H) hb H
  rw [twist_init h₀] at hu'
  have ht : gn 1 (twist (u 0) f H) ≤ L*a :=
    (twist_norm h₀ hf H).trans (max_le he (le_mul_of_one_le_left ha.le hL))
  have h' : a ≤ C * L * max w (a*(L*a)) := calc
    _ ≤ (L * gn 1 (initial u))*a := le_mul_of_one_le_left ha.le hA
    _ = L*(gn 1 (initial u)*a) := mul_assoc _ _ _
    _ ≤ L*(C*max w (a*(L*a))) := by
      apply mul_le_mul_of_nonneg_left _ hL0.le
      exact h.trans (mul_le_mul_of_nonneg_left
        (hu'.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left ht ha.le))) (one_pos.trans_le hc).le)
    _ = _ := by ring
  rw [mul_max_of_nonneg _ _ (one_pos.trans_le hcl).le] at h'
  apply (le_max_iff.mp h').resolve_right
  have hx := mul_lt_mul_of_pos_right htiny ha
  change C * L * (L * a) * a < 1 * a at hx
  linarith
#print axioms large_shift
end Multiplicity
