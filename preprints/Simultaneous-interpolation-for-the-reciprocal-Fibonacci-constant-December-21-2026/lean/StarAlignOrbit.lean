module

public import StarAlignSample
public import JetPositiveAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3000000

open Filter Metric Set Polynomial
open scoped Topology PowerSeries goldenRatio

noncomputable section

namespace FibFrame.Packed

open Thin Gates

def starOrbit (j : ℕ) : ℂ := starX*starQ^j

def starEntry (p : GoldenField[X]) (y : ℂ) : ℂ := (p.map plusComplex).eval y

def starResidual (y : ℂ) : ℂ :=
  (starEntry reverseT.c y * starA y + starEntry reverseT.d y * starB y) * starA (starQ*y) -
    (starEntry reverseT.a y * starA y + starEntry reverseT.b y * starB y) * starB (starQ*y)

theorem starA_differentiable : DifferentiableOn ℂ starA (ball 0 1) :=
  star_sum_differentiable starX_le starQ_le

theorem starB_differentiable : DifferentiableOn ℂ starB (ball 0 1) := by
  unfold starB
  exact (by fun_prop : DifferentiableOn ℂ (fun y : ℂ => starX*y^7) (ball 0 1)).fun_mul
    (star_other_sum_differentiable starX_le starQ_le)

private theorem star_entry_differentiable (p : GoldenField[X]) :
    DifferentiableOn ℂ (starEntry p) (ball 0 1) := by
  unfold starEntry
  fun_prop

private theorem star_scale_differentiable {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) : DifferentiableOn ℂ (fun y => f (starQ*y)) (ball 0 1) := by
  apply hf.comp (by fun_prop)
  intro y hy
  rw [mem_ball_zero_iff,norm_mul]
  have h := mem_ball_zero_iff.mp hy
  exact (mul_le_of_le_one_left (norm_nonneg y) (starQ_le.trans (by norm_num))).trans_lt h

theorem starResidual_analytic : AnalyticOnNhd ℂ starResidual (ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  unfold starResidual
  have h₁ := ((star_entry_differentiable reverseT.c).fun_mul starA_differentiable).fun_add
    ((star_entry_differentiable reverseT.d).fun_mul starB_differentiable)
  have h₂ := ((star_entry_differentiable reverseT.a).fun_mul starA_differentiable).fun_add
    ((star_entry_differentiable reverseT.b).fun_mul starB_differentiable)
  exact (h₁.fun_mul (star_scale_differentiable starA_differentiable)).fun_sub
    (h₂.fun_mul (star_scale_differentiable starB_differentiable))

private theorem starEntry_sample (p : GoldenField[X]) (n : ℕ) :
    starEntry p (starQ^n) = (goldenEmbPlus (p.eval (goldenX n)⁻¹) : ℝ) := by
  unfold starEntry
  rw [← starArg_eq]
  change (p.map plusComplex).eval (plusComplex (goldenX n)⁻¹) =
    plusComplex (p.eval (goldenX n)⁻¹)
  exact Polynomial.eval_map_apply (p := p) plusComplex _

theorem starResidual_sample {n : ℕ} (hn : 2 ≤ n) : starResidual (starQ^n) = 0 := by
  have hraw := (plus_step n hn).2
  simp only [evalAt,atX,Block.map] at hraw
  have hstep : starEntry reverseT.c (starQ^n) + starEntry reverseT.d (starQ^n)*(slope n : ℂ) =
      (starEntry reverseT.a (starQ^n) + starEntry reverseT.b (starQ^n)*(slope n : ℂ))*
        (slope (n+1) : ℂ) := by
    simp only [starEntry_sample]
    exact_mod_cast hraw
  unfold starResidual
  rw [← pow_succ',← star_sample_cross hn,← star_sample_cross (by omega : 2 ≤ n+1)]
  linear_combination (starA (starQ^n)*starA (starQ^(n+1))) * hstep

theorem star_frequently_of_eventually {p : ℂ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, p (starQ^n)) : ∃ᶠ y in 𝓝[≠] (0:ℂ), p y := by
  have ht : Tendsto (fun n : ℕ => starQ^n) atTop (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one (starQ_le.trans_lt (by norm_num)), ?_⟩
    exact Eventually.of_forall fun n => by simpa using pow_ne_zero n starQ_ne
  intro hn
  have hf : ∀ᶠ _ : ℕ in atTop, False := (h.and (ht.eventually hn)).mono fun _ hv => hv.2 hv.1
  exact (show (atTop : Filter ℕ) ≠ ⊥ from NeBot.ne inferInstance) (eventually_false_iff_eq_bot.mp hf)

theorem starResidual_on_ball {y : ℂ} (hy : y ∈ ball 0 1) : starResidual y = 0 := by
  have hf : ∃ᶠ y in 𝓝[≠] (0:ℂ), starResidual y = 0 := star_frequently_of_eventually
    ((eventually_ge_atTop (2:ℕ)).mono fun _ hn => starResidual_sample hn)
  apply starResidual_analytic.eqOn_of_preconnected_of_frequently_eq
      (g := fun _ => (0:ℂ)) (by fun_prop) ((convex_ball (0:ℂ) 1).isPreconnected) (by simp) hf hy

theorem starOrbit_succ (j : ℕ) : starOrbit (j+1) = starQ*starOrbit j := by
  unfold starOrbit
  rw [pow_succ]
  ring

theorem starOrbit_mem_ball (j : ℕ) : starOrbit j ∈ ball 0 1 := by
  rw [mem_ball_zero_iff,starOrbit,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (star_norm_pow_le j)).trans_lt (starX_le.trans_lt (by norm_num))

theorem starOrbit_transfer (j : ℕ) :
    (starEntry reverseT.c (starOrbit j)*starA (starOrbit j) +
      starEntry reverseT.d (starOrbit j)*starB (starOrbit j))*starA (starOrbit (j+1)) =
    (starEntry reverseT.a (starOrbit j)*starA (starOrbit j) +
      starEntry reverseT.b (starOrbit j)*starB (starOrbit j))*starB (starOrbit (j+1)) := by
  rw [starOrbit_succ]
  exact sub_eq_zero.mp (starResidual_on_ball (starOrbit_mem_ball j))

end FibFrame.Packed
