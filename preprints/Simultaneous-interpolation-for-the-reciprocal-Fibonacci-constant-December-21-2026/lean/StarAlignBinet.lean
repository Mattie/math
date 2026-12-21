module

public import StarAlignValues
public import StarAlignSigns

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open MeasureScout
open scoped goldenRatio

noncomputable section

namespace FibFrame.Packed

def starAlpha : ℂ := (φ : ℝ)
def starDelta : ℂ := (Real.sqrt 5 : ℝ)

private theorem starAlpha_ne : starAlpha ≠ 0 := by
  unfold starAlpha
  exact_mod_cast Real.goldenRatio_pos.ne'

private theorem starDelta_ne : starDelta ≠ 0 := by
  unfold starDelta
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5)).ne'

private theorem starX_inv : starX = starAlpha⁻¹ := by simp [starX,starAlpha]

private theorem star_psi : (ψ : ℂ) = starAlpha*starQ := by
  have h : ψ = -φ⁻¹ := by
    apply (mul_right_cancel₀ Real.goldenRatio_pos.ne')
    rw [Real.goldenConj_mul_goldenRatio, neg_mul, inv_mul_cancel₀ Real.goldenRatio_pos.ne']
  have hC : (ψ : ℂ) = -starAlpha⁻¹ := by unfold starAlpha; exact_mod_cast h
  rw [hC,starQ,starX_inv]
  field_simp [starAlpha_ne]

private theorem star_fib (k : ℕ) : (MeasureScout.F k : ℂ) = starAlpha^k*(1-starQ^k)/starDelta := by
  rw [show (MeasureScout.F k:ℂ) = ((Nat.fib k : ℝ):ℂ) by simp [MeasureScout.F], Real.coe_fib_eq]
  rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_pow,star_psi,mul_pow]
  unfold starAlpha starDelta
  ring

private theorem star_fib_ratio_two {a b c d k : ℕ} (hk : a+c+k = b+d) :
    (MeasureScout.F a : ℂ)/MeasureScout.F b * ((MeasureScout.F c : ℂ)/MeasureScout.F d) =
      starX^k * (((1-starQ^a)*(1-starQ^c))/((1-starQ^b)*(1-starQ^d))) := by
  rw [star_fib a,star_fib b,star_fib c,star_fib d,starX_inv]
  have hd (n : ℕ) : starAlpha^n ≠ 0 := pow_ne_zero _ starAlpha_ne
  calc
    starAlpha^a*(1-starQ^a)/starDelta / (starAlpha^b*(1-starQ^b)/starDelta) *
        (starAlpha^c*(1-starQ^c)/starDelta / (starAlpha^d*(1-starQ^d)/starDelta)) =
      (starAlpha^(a+c)/starAlpha^(b+d)) *
        (((1-starQ^a)*(1-starQ^c))/((1-starQ^b)*(1-starQ^d))) := by
      simp only [pow_add,div_eq_mul_inv,mul_inv_rev,inv_inv]
      calc
        _ = (starDelta * starDelta⁻¹)^2 *
            ((starAlpha^a*starAlpha^c*((starAlpha^b)⁻¹*(starAlpha^d)⁻¹)) *
              ((1-starQ^a)*(1-starQ^c)*((1-starQ^b)⁻¹*(1-starQ^d)⁻¹))) := by ring
        _ = _ := by rw [mul_inv_cancel₀ starDelta_ne,one_pow,one_mul]; ring
    _ = _ := by
      rw [← hk,pow_add starAlpha (a+c) k,div_mul_eq_div_div,div_self (hd _),one_div,inv_pow]

private theorem star_fib_ratio_one {a b k : ℕ} (hk : a+k=b) :
    (MeasureScout.F a : ℂ)/MeasureScout.F b = starX^k*((1-starQ^a)/(1-starQ^b)) := by
  rw [star_fib a,star_fib b,← hk,pow_add,starX_inv]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_pow]
  have hΔ := mul_inv_cancel₀ starDelta_ne
  have hα := mul_inv_cancel₀ (pow_ne_zero a starAlpha_ne)
  calc
    _ = ((starDelta*starDelta⁻¹)*(starAlpha^a*(starAlpha^a)⁻¹)) *
        ((starAlpha⁻¹)^k*((1-starQ^a)*(1-starQ^(a+k))⁻¹)) := by ring
    _ = _ := by rw [hΔ,hα,mul_one,one_mul,inv_pow]

private theorem star_geom_factor (n : ℕ) :
    (e n : ℂ)*starX^(2*n+1) = starX*starQ^n := by
  rw [starQ,show -starX^2 = (-1:ℂ)*starX^2 by ring,mul_pow,← pow_mul,pow_add]
  simp only [e,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,pow_one]
  ring

private theorem star_geom_factor_first (n : ℕ) :
    (e n : ℂ)*starX^(14*n+1) = starX*(starQ^n)^7 := by
  rw [show (starQ^n)^7 = (starQ^7)^n by rw [← pow_mul,mul_comm,pow_mul],
    show starQ^7 = (-1:ℂ)*starX^14 by unfold starQ; ring,
    mul_pow,← pow_mul,pow_add]
  simp only [e,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,pow_one]
  ring

def starStepFamily (x q y : ℂ) (i r : ℕ) : ℂ :=
  x*y * ((1-q^(r+1)*y^12)*(1-q^(r+i+1)*y^14)) /
    ((1-q^(r+1))*(1-q^(r+i+2)*y^28))

theorem star_binomial_step (n i r : ℕ) :
    (term (6*(2*n)) n (2*n+i) (r+1) : ℂ) =
      starStepFamily starX starQ (starQ^n) i r * (term (6*(2*n)) n (2*n+i) r : ℂ) := by
  have h := congrArg (fun z : ℚ => (z : ℂ)) (starAlign_signed_ratio (6*(2*n)) n (2*n+i) r)
  push_cast at h
  rw [h,star_fib_ratio_two (k := 2*n+1) (by omega)]
  unfold starStepFamily
  rw [show 6*(2*n)+r+1 = 12*n+(r+1) by omega,
    show 6*(2*n)+(2*n+i)+r+1 = 14*n+(r+i+1) by omega,
    show 6*(2*n)+2*n+(2*n+i)+(6*(2*n)+1+r)+1 = 28*n+(r+i+2) by omega]
  simp only [pow_add, mul_comm 12 n, mul_comm 14 n, mul_comm 28 n, pow_mul]
  rw [← star_geom_factor]
  ring

theorem star_binomial_first (n : ℕ) :
    (term (6*(2*n)) n (2*n+1) 0 : ℂ) =
      starX*(starQ^n)^7 * (term (6*(2*n)) n (2*n) 0 : ℂ) *
        ((1-starQ*(starQ^n)^14)/(1-starQ^2*(starQ^n)^28)) := by
  have ha : Even (6*(2*n)) := ⟨6*n, by omega⟩
  have h := congrArg (fun z : ℚ => (z : ℂ)) (starAlign_first_pair (6*(2*n)) n (2*n) ha)
  push_cast at h
  rw [h,star_fib_ratio_one (k := 14*n+1) (by omega)]
  rw [show 6*(2*n)+2*n+1 = 14*n+1 by omega,
    show 6*(2*n)+2*n+2*n+(6*(2*n)+1)+1 = 28*n+2 by omega]
  simp only [pow_add, mul_comm 14 n, mul_comm 28 n, pow_mul]
  rw [← star_geom_factor_first]
  ring

end FibFrame.Packed
