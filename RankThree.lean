module

public import Improve

@[expose] public section

namespace Multiplicity
open Polynomial Real
variable {p H k b t : ℕ} [Fact p.Prime] {r s L : ℝ} {g h f : (PadicComplex p)[X]}

noncomputable def widthCost (b : ℕ) := (2*(b:ℝ))^2 * exp 2

theorem width_one (hb : 0 < b) : 1 ≤ widthCost b := by
  have h : (1:ℝ) ≤ b := by exact_mod_cast hb
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (one_le_exp_iff.mpr (by norm_num))

theorem rank_three (hr : 0 < r) (hr' : r ≤ exp (-1/(b:ℝ))) (hs : 1 ≤ s)
    (hb : 0 < b) (hH : 0 < H) (hk : k+3+b ≤ H+b)
    (hi : Last (f:PowerSeries (PadicComplex p)) r t) (hm : H+b ≤ t)
    (hw : Last (triple g h f : PowerSeries (PadicComplex p)) s k)
    (hf : gn 1 f = 1) (hg : gn 1 g ≤ 1) (hh : gn 1 h ≤ 1)
    (hL : 1 ≤ L)
    (he : gn 1 (f-X^H*g) ≤ L*(r^b)^2)
    (hl : ‖(H:PadicComplex p)‖ ≤ L*gn 1 (triple g h f))
    (hu : ‖(H:PadicComplex p)‖ ≤ (r^b)^2)
    (htiny : L*r^b*exp 1*widthCost b*(exp 1*(L*(r^b)^2)) < ‖(H:PadicComplex p)‖) :
    ∃ ρ : ℝ, exp (-1/(b:ℝ)) ≤ ρ ∧ ρ ≤ 1 ∧
      ρ^H * ‖(H:PadicComplex p)‖ * r^(k+3) ≤
      ρ^(k+3) * r^(H+b) * r^b * widthCost b * exp 2 := by
  have hl0 := zero_lt_one.trans_le hL
  have hc := width_one hb
  have hc0 := zero_lt_one.trans_le hc
  have hx := one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1)
  have h0 : exp (-1/(b:ℝ)) ≤ 1 := exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hr1 := hr'.trans h0
  have hfr := gn_high hr hr1 hi hm hf
  have hraw := raw_inner hr hr1 hs hw hh hfr hk
  let δ := L*(r^b)^2
  let x := r^b
  have hd0 : 0 < δ := by unfold δ;positivity
  have hx0 : 0 < x := pow_pos hr b
  have hd : δ < gn r g := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hl0 hx0).le
    calc
      _ ≤ L*x*exp 1*widthCost b*(exp 1*δ) := by
        exact mul_le_mul ((le_mul_of_one_le_right (by positivity) hx).trans
          (le_mul_of_one_le_right (by positivity) hc)) (le_mul_of_one_le_left hd0.le hx)
          hd0.le (by positivity)
      _ < ‖(H:PadicComplex p)‖ := htiny
      _ ≤ L*gn 1 (triple g h f) := hl
      _ ≤ L*x*gn r g := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hraw hl0.le
  obtain ⟨ρ,P,T,hρ,hρ1,hT,hP,hP',hcap,hM,hend⟩ := pick_radius g h hh hb
  have hD : 0 ≤ P/T^2 := by positivity
  have hstrong := strengthened hr hr' h0 (band_cost hb le_rfl) hi hm he hd hd0.le
    hend hc0 hD
  have hunit := strong_unit hr hr1 hs hw hfr hk hc0 hD hstrong
  have hsmall : exp 1 * δ < P/T^2 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ L*x^2*exp 1*widthCost b)
    have hxx : x^2 ≤ x := pow_le_of_le_one hx0.le (pow_le_one₀ hr.le hr1) (by decide)
    refine lt_of_le_of_lt ?_ (htiny.trans_le (hl.trans ?_))
    · change L*x^2*exp 1*widthCost b*(exp 1*δ) ≤ L*x*exp 1*widthCost b*(exp 1*δ)
      gcongr
    exact (mul_le_mul_of_nonneg_left hunit hl0.le).trans (by unfold x;exact le_of_eq (by ring))
  have hrρ := hr'.trans hρ
  have hd' : x^2 ≤ δ := le_mul_of_one_le_left (sq_nonneg _) hL
  have herr := band_transfer hr hrρ hρ1 (band_cost hb hρ) he hd' hfr
  have ha := hu.trans (hd'.trans (le_mul_of_one_le_left hd0.le hx))
  have hl' := cap_lower (hr.trans_le hrρ) hH hT hP hP'
    ((gn_shrink (hr.trans_le hrρ) hρ1 _).trans hg) hcap hM herr ha hsmall
  exact ⟨ρ,hρ,hρ1,strong_compare hr hrρ hρ1 hs (band_cost hb hρ) hi hm he hd hd0.le hw
    hc0 ((mul_pos (exp_pos _) hd0).trans hsmall) hstrong hl'⟩
#print axioms rank_three
end Multiplicity
