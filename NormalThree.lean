module

public import Rotate

@[expose] public section

namespace Multiplicity
open Polynomial Real
variable {p H k b B D : ℕ} [Fact p.Prime] {r s ε : ℝ}

set_option maxHeartbeats 800000 in
theorem normal_three (hn : Normal p 1 (H+b) k r s) (hr : 0 < r) (hr1 : r ≤ 1)
    (hr' : r ≤ exp (-1/(b:ℝ))) (hs : 1 ≤ s)
    (hb : 0 < b) (hH : 0 < H) (hk : k+3+b ≤ H+b)
    (hB : 1 ≤ B) (hm : 2^(1+1)*B < H+b) (hb' : b ≤ D)
    (hmin : FloorNorm p (H+b) (2^(1+1)*B) ‖(H:PadicComplex p)‖)
    (hrb : r^B ≤ ε) (hε : factor 1 B D * ε < ‖(H:PadicComplex p)‖)
    (hdec : Decay (H+b) B (tri (1+2)) r s ε)
    (hu : ‖(H:PadicComplex p)‖ ≤ (r^b)^2)
    (hsmall : factor 1 B D*r^b < 1)
    (htiny : factor 1 B D*r^b*exp 1*widthCost b*(exp 1*(factor 1 B D*(r^b)^2)) <
      ‖(H:PadicComplex p)‖) :
    ∃ ρ : ℝ, exp (-1/(b:ℝ)) ≤ ρ ∧ ρ ≤ 1 ∧
      ρ^H * ‖(H:PadicComplex p)‖ * r^(k+3) ≤
      ρ^(k+3) * r^(H+b) * r^b * widthCost b * exp 2 := by
  obtain ⟨u,f,J,t,i,h,hg,hf,ht,hft,hmt,hi,hmi,hw⟩ := hn
  have hfr := gn_high hr hr1 hi hmi hf
  have he := (pow_pos hr B).le.trans hrb
  have hp := factor_one 1 B D
  have he1 := (le_mul_of_one_le_left he hp).trans_lt
    (hε.trans_le (IsUltrametricDist.norm_natCast_le_one _ _))
  obtain ⟨hJ,hl,hh⟩ := tails h hg hf ht hft hmt he1 hr hr1 hrb hfr
    (minor_decay u f hr hr1 hs (by omega) hg hfr hw hdec)
  obtain ⟨ha,c,hc,hc'⟩ := located u f J hJ (by rw [h.det,norm_one]) hB hm hg hf
    hH (by omega : H ≤ H+b+D) (by omega) hmin he hε hl hh
  have hch := charged u f c hr hr1 hs hg hc hf hi hmi hw hc'
  rw [Nat.sub_eq_zero_of_le (by omega : H ≤ H+b),Nat.add_sub_cancel_left,zero_add] at hch
  have hcl := close_unit_bound hr hr1 hk (gn_pos one_pos (last_ne_poly hw)) hsmall hch
  have hsmall' := hc'.trans (mul_le_mul_of_nonneg_left hcl (zero_le_one.trans hp))
  have he' : factor 1 B D*(r^b)^2 < 1 := by
    rw [sq,← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg (zero_le_one.trans hp) (by positivity))
      (pow_le_one₀ hr.le hr1)).trans_lt hsmall
  obtain ⟨hz,v,hv,hv',hw'⟩ := rotate u c f hg hc hs hw hf (hsmall'.trans_lt he')
  exact rank_three hr hr' hs hb hH hk hi hmi hv' hf hz.le hv hp hsmall'
    (by rw [hw'];exact ha) hu htiny
#print axioms normal_three
end Multiplicity
