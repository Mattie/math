module

public import VandNorm

@[expose] public section

namespace Multiplicity

variable {p b u q D H e j : ℕ} [hp : Fact p.Prime]

theorem norm_nat_pow (p d : ℕ) [hp : Fact p.Prime] :
    ‖((p^d:ℕ):PadicComplex p)‖ = (p:ℝ)^(-(d:ℝ)) := by
  simpa [padicValNat.prime_pow] using norm_diff p (i := 0) (a := p^d) (pow_pos hp.out.pos d)

theorem dom_add {K : Type*} [NormedField K] [IsUltrametricDist K] {x y : K}
    (h : ‖x‖ < ‖y‖) : ‖x+y‖ = ‖y‖ := by
  have H := IsUltrametricDist.norm_add_le_max (-x) (x+y)
  rw [neg_add_cancel_left, norm_neg] at H
  exact le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le le_rfl))
    ((le_max_iff.mp H).resolve_left h.not_ge)

theorem dom_sub {K : Type*} [NormedField K] [IsUltrametricDist K] {x y : K}
    (h : ‖x‖ < ‖y‖) : ‖x-y‖ = ‖y‖ := by
  rw [sub_eq_add_neg, dom_add (by rwa [norm_neg] : ‖x‖ < ‖-y‖), norm_neg]

theorem square_val (hb : b = p^j) (hH : H = p^e) (hj : 1 < j) (he : j < e)
    (hu : ¬ p ∣ u) (hd : padicValNat p D = 1) (hq : q + D = H+b) :
    ‖(u:PadicComplex p)‖ = 1 ∧ ‖(q:PadicComplex p)‖ = (p:ℝ)^(-(1:ℝ)) ∧
    ‖(q:PadicComplex p)-b‖ = (p:ℝ)^(-(1:ℝ)) ∧ ‖(q:PadicComplex p)-u‖ = 1 ∧
    ‖(b:PadicComplex p)/(H+b:ℕ)‖ = 1 ∧ ‖((H+u:ℕ):PadicComplex p)‖ = 1 := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h0 : (0:ℝ) < p := by linarith
  have ha := norm_nat_pow p j
  rw [← hb] at ha
  have hA := norm_nat_pow p e
  rw [← hH] at hA
  have hu0 : 0 < u := Nat.pos_of_ne_zero fun h => hu (h ▸ dvd_zero _)
  have hu' : ‖(u:PadicComplex p)‖ = 1 := by
    simpa [padicValNat.eq_zero_of_not_dvd hu] using norm_diff p (i := 0) hu0
  have hd0 : 0 < D := by
    by_contra! h
    simp [show D=0 by omega] at hd
  have hD : ‖(D:PadicComplex p)‖ = (p:ℝ)^(-(1:ℝ)) := by
    simpa [hd] using norm_diff p (i := 0) hd0
  have hh : ‖(H:PadicComplex p)‖ < ‖(b:PadicComplex p)‖ := by
    rw [hA, ha, Real.rpow_lt_rpow_left_iff h1]; exact neg_lt_neg (by exact_mod_cast he)
  have hbd : ‖(b:PadicComplex p)‖ < ‖(D:PadicComplex p)‖ := by
    rw [ha,hD,Real.rpow_lt_rpow_left_iff h1]; exact neg_lt_neg (by exact_mod_cast hj)
  have hdu : ‖(D:PadicComplex p)‖ < ‖(u:PadicComplex p)‖ := by
    rw [hD,hu']; exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by norm_num)
  have hmb : ‖((H+b:ℕ):PadicComplex p)‖ = ‖(b:PadicComplex p)‖ := by
    rw [Nat.cast_add, dom_add hh]
  have hqd : ‖(q:PadicComplex p)‖ = ‖(D:PadicComplex p)‖ := by
    have h : (q:PadicComplex p) = ((H+b:ℕ):PadicComplex p)-D := by rw [← hq, Nat.cast_add, add_sub_cancel_right]
    rw [h, dom_sub (hmb.trans_lt hbd)]
  refine ⟨hu',hqd.trans hD,?_,(dom_sub (hqd.trans_lt hdu)).trans hu',?_,?_⟩
  · rw [norm_sub_rev,dom_sub (hbd.trans_eq hqd.symm),hqd,hD]
  · rw [norm_div,hmb,ha,div_self (Real.rpow_pos_of_pos h0 _).ne']
  · rw [Nat.cast_add,dom_add (hh.trans (hbd.trans hdu)),hu']

end Multiplicity
