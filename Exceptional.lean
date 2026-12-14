module

public import SwapLow

@[expose] public section

namespace Multiplicity
open Polynomial
variable {p n B H : ℕ} [Fact p.Prime] {g : Fin (n+1) → (PadicComplex p)[X]}
  {f : (PadicComplex p)[X]} {J : Fin (n+1) → ℕ}

theorem penalty_mono {i j a b : ℕ} (hi : i ≤ j) (ha : a ≤ b) :
    penalty i a ≤ penalty j b := by
  have ht : tri i ≤ tri j := by
    induction j,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => rw [tri_succ];omega
  apply le_trans (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ a+1)
    (show (a:ℝ)+1 ≤ b+1 by gcongr) (tri i))
  exact pow_le_pow_right₀ (by simp) ht

theorem unit_minor_lower {l : ℕ} {G : Fin l → (PadicComplex p)[X]} {I : Fin l → ℕ}
    (hI : ∀ i, I i ≤ B) (hM : ‖minor G I‖ = 1) :
    1 ≤ penalty l B * gn 1 (initial G) := by
  have h := polynomial_minor one_pos G I B hI
  rw [one_pow,mul_one,mul_one,← minor,hM] at h
  exact h

theorem exceptional (hH : 0 < H) (hJ : ∀ i, J i ≤ B) (hM : ‖minor g J‖ = 1)
    (hg : ∀ i, gn 1 (g i) ≤ 1) (hf : gn 1 f = 1)
    (hd : ∀ i, (g i).natDegree ≤ B) (hdf : f.natDegree ≤ B)
    (hsm : ‖(H:PadicComplex p)‖ ^ (n+1) ≤
      penalty (n+1) B * gn 1 (initial (appendCol g (X^H*f)))) :
    let L := penalty (n+2) (2*B+1)
    let w := gn 1 (initial (appendCol g (X^H*f)))
    ‖(H:PadicComplex p)‖ ≤ L^(3*n+2)*w ∧
      ∃ c : Fin (n+1) → PadicComplex p, (∀ i, ‖c i‖ ≤ 1) ∧
        gn 1 (f-lin g c) ≤ L^(3*n+3)*w := by
  intro L w
  let a := ‖(H:PadicComplex p)‖
  have ha : 0 < a := norm_pos_iff.mpr (by exact_mod_cast hH.ne')
  have hL : 1 ≤ L := penalty_one _ _
  have hL0 := one_pos.trans_le hL
  have hw : 0 ≤ w := gn_nonneg one_pos _
  have hb : penalty (n+1) B ≤ L := penalty_mono (by omega) (by omega)
  have hc : penalty (n+1) (2*B+1) ≤ L := penalty_mono (by omega) le_rfl
  have hdL : penalty (n+2) B ≤ L := penalty_mono le_rfl (by omega)
  obtain ⟨c,hc',he⟩ := close_coeffs hJ hM hg hf hd hdf H
  have he' : gn 1 (f-lin g c) ≤ L * max w a :=
    he.trans (mul_le_mul_of_nonneg_right hdL (le_max_of_le_left hw))
  have hw' : w ≤ L^(3*n+2)*w := le_mul_of_one_le_left hw (one_le_pow₀ hL)
  have hh : a ≤ L^(3*n+2)*w := by
    rcases le_or_gt a w with h|h
    · exact h.trans hw'
    rw [max_eq_right h.le] at he'
    by_cases hsmall : L^3 * a < 1
    · have hq : L*a < 1 := (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hL (by decide : 3 ≠ 0)) ha.le).trans_lt hsmall
      obtain ⟨u,h0,hu,hu',hdu,hA,hW⟩ := choose_first hg hd hc' hf (he'.trans_lt hq) (X^H*f)
      have hA' : 1 ≤ L * gn 1 (initial u) := by
        rw [hA]
        exact (unit_minor_lower hJ hM).trans (mul_le_mul_of_nonneg_right hb (gn_nonneg one_pos _))
      have ht : penalty (n+1) (2*B+1) * L * (L*a) < 1 := by
        apply lt_of_le_of_lt _ hsmall
        rw [show L^3*a = L*L*(L*a) by ring]
        gcongr
      have hR := large_shift hH hu hu' hf hdu hdf hL hA' (by rwa [h0]) ht
      rw [hW] at hR
      exact hR.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hc hL0.le).trans (by rw [← sq]; exact pow_le_pow_right₀ hL (by omega))) hw)
    have hlo := le_of_not_gt hsmall
    calc
      a ≤ (L^3*a)^n*a := le_mul_of_one_le_left ha.le (one_le_pow₀ hlo)
      _ = L^(3*n)*a^(n+1) := by rw [mul_pow,pow_mul,pow_succ a,mul_assoc]
      _ ≤ L^(3*n)*(L*w) := mul_le_mul_of_nonneg_left
        (hsm.trans (mul_le_mul_of_nonneg_right hb hw)) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) hw
  refine ⟨hh,c,hc',?_⟩
  exact he'.trans ((mul_le_mul_of_nonneg_left (max_le hw' hh) hL0.le).trans
    (by rw [← mul_assoc,← pow_succ']))
#print axioms exceptional
end Multiplicity
