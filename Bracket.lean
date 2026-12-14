module

public import TwistLower
public import ShiftNorm

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n B : ℕ} [Fact p.Prime] {g f : (PadicComplex p)[X]}

theorem bracket_norm (g f : (PadicComplex p)[X]) :
    gn 1 (bracket g f) ≤ gn 1 g * gn 1 f := by
  rw [bracket,gn_mul one_pos,gn_X,one_mul,pairW]
  apply (gn_sub one_pos _ _).trans
  rw [gn_mul one_pos,gn_mul one_pos,mul_comm (gn 1 f)]
  exact max_le (mul_le_mul_of_nonneg_left (gn_der _) (gn_nonneg one_pos _))
    (mul_le_mul_of_nonneg_right (gn_der _) (gn_nonneg one_pos _))

theorem bracket_deg (hg : g.natDegree ≤ B) (hf : f.natDegree ≤ B) :
    (bracket g f).natDegree ≤ 2*B+1 := by
  apply natDegree_mul_le.trans
  rw [natDegree_X]
  have := pair_degree g f
  omega

theorem twist_deg (hg : g.natDegree ≤ B) (hf : f.natDegree ≤ B) (H : ℕ) :
    (twist g f H).natDegree ≤ 2*B+1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le (bracket_deg hg hf)
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  exact natDegree_mul_le.trans (by omega)

theorem twist_norm (hg : gn 1 g = 1) (hf : gn 1 f = 1) (H : ℕ) :
    gn 1 (twist g f H) ≤ max (gn 1 (f-g)) ‖(H:PadicComplex p)‖ := by
  have he : bracket g f = bracket g (f-g) := by
    unfold bracket pairW;rw [map_sub];ring
  apply (gn_add_le one_pos _ _).trans
  rw [he,gn_mul one_pos,gn_mul one_pos,hg,hf,gn_C,mul_one,mul_one]
  apply max_le_max _ le_rfl
  simpa only [hg,one_mul] using bracket_norm g (f-g)

variable {u : Fin (n+1) → (PadicComplex p)[X]}

noncomputable def reduced (u : Fin (n+1) → (PadicComplex p)[X]) (i : Fin n) :=
  bracket (u 0) (u i.succ)

theorem gn1_ne (hg : gn 1 g = 1) : g ≠ 0 := by
  intro h;rw [h,gn_zero] at hg;norm_num at hg

theorem reduced_norm (hg : gn 1 (u 0) = 1) :
    gn 1 (initial (reduced u)) = gn 1 (initial u) := by
  have h := congrArg (gn 1) (init_step u (gn1_ne hg))
  rw [gn_mul one_pos,gn_mul one_pos,gn_pow one_pos,hg,one_pow,one_mul,one_mul] at h
  exact (init_X_mul (lowerCols u)).trans h.symm

theorem twist_init (hg : gn 1 (u 0) = 1) (f : (PadicComplex p)[X]) (H : ℕ) :
    gn 1 (initial (appendCol (reduced u) (X^H * twist (u 0) f H))) =
      gn 1 (initial (appendCol u (X^H*f))) := by
  have e : appendCol (reduced u) (X^H*twist (u 0) f H) =
      fun i => X * appendCol (lowerCols u) (pairW (u 0) (X^H*f)) i := by
    funext i
    cases i using Fin.lastCases with
    | last => rw [append_high,append_high,← bracket_shift];rfl
    | cast i => rw [append_low,append_low];rfl
  rw [e,init_X_mul,aug_step u _ (gn1_ne hg),gn_mul one_pos,gn_pow one_pos,hg,one_pow,one_mul]
end Multiplicity
