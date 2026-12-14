module

public import Pair
public import Peak
public import SquareVal

@[expose] public section

namespace Multiplicity
open Polynomial Filter
variable {K : Type*} [NormedField K] {p : ℕ} [hp : Fact p.Prime]

theorem tiny_nat (p : ℕ) [hp : Fact p.Prime] {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ‖((N+2:ℕ):PadicComplex p)‖ < ε := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h : ‖(p : PadicComplex p)‖ < 1 := by
    have h' := norm_nat_pow p 1
    rw [pow_one] at h'
    rw [h']; exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by simp)
  obtain ⟨n,hn,h2⟩ :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).eventually (gt_mem_nhds he)).and
      ((tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt).eventually (eventually_ge_atTop 2))).exists
  refine ⟨p^n-2,?_⟩
  rwa [Nat.sub_add_cancel h2,Nat.cast_pow,norm_pow]

theorem clear_power (g f : K[X]) (N : ℕ) :
    ep (g^(N+1)*f) =
      g^N * (X*pairW g f + C ((N+2:ℕ):K) * (ep g*f)) := by
  rw [ep, derivative_mul, derivative_pow_succ, ep, pairW,pow_succ]
  simp only [Nat.cast_add,Nat.cast_ofNat,map_add,map_one,map_ofNat]
  ring

variable [IsUltrametricDist K] {g f : K[X]} {i j : ℕ}

theorem clear_lower (N : ℕ) (hg : Last (g:PowerSeries K) 1 i)
    (hf : Last (f:PowerSeries K) 1 j) :
    gn 1 g * gn 1 f * ‖(((N+1)*i+j:ℕ):K)‖ ≤
      max (gn 1 (pairW g f)) (‖((N+2:ℕ):K)‖ * (gn 1 g * gn 1 f)) := by
  have hp : 0 < gn 1 g := gn_pos one_pos (by
    intro he; have := hg.pos; simp [he,weight] at this)
  have hl : Last ((g^(N+1)*f:K[X]):PowerSeries K) 1 ((N+1)*i+j) := by
    rw [coe_mul,coe_pow];exact (hg.pow one_pos _).mul hf one_pos
  have h := coeff_gn (ep (g^(N+1)*f)) ((N+1)*i+j)
  rw [ep_coeff,norm_mul,peak hl,gn_mul one_pos,gn_pow one_pos,clear_power,gn_mul one_pos,
    gn_pow one_pos, pow_succ,mul_assoc,mul_assoc] at h
  rw [mul_assoc]
  apply le_trans (le_of_mul_le_mul_left h (pow_pos hp N))
  apply (gn_add_le one_pos _ _).trans
  rw [gn_mul one_pos, gn_X,one_mul,gn_mul one_pos,gn_C,gn_mul one_pos]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (gn_ep g) (gn_nonneg one_pos _)) (norm_nonneg _))

end Multiplicity
