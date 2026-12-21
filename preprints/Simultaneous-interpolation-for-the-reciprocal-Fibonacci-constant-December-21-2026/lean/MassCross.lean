module

public import MassCrossRamp

@[expose] public section

noncomputable section
namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric

def ranks (D n : ℕ) := Ioc D (100*n)

def A₁ : ℝ := ((b+c:ℚ):ℝ)
def A₂ : ℝ := ((a+FibonacciSpacing.Numeric.e:ℚ):ℝ)
def A₃ : ℝ := ((a+v:ℚ):ℝ)
def crossingWeight (n d : ℕ) : ℝ :=
  6*rankRamp A₁ 12 n d+(1/2:ℝ)*rankRamp A₂ 24 n d+2*rankRamp A₃ 8 n d

def crossingCoefficient : ℝ := 288*A₁^3+96*A₂^3+(128/3:ℝ)*A₃^3

theorem A₁_pos : 0 < A₁ := by norm_num [A₁,b,c]
theorem A₂_pos : 0 < A₂ := by norm_num [A₂,a,FibonacciSpacing.Numeric.e]
theorem A₃_pos : 0 < A₃ := by norm_num [A₃,a,v]

theorem crossingCoefficient_nonneg : 0 ≤ crossingCoefficient := by
  have h₁ := A₁_pos
  have h₂ := A₂_pos
  have h₃ := A₃_pos
  unfold crossingCoefficient
  positivity

theorem prior_le_limit : (prior:ℝ) ≤ MeasureScout.Density.c*crossingCoefficient := by
  have h : (FibonacciMass.rho:ℝ) ≤ MeasureScout.Density.c := FibonacciMass.rho_le
  have he : (prior:ℝ) = (FibonacciMass.rho:ℝ)*crossingCoefficient := by
    unfold prior FibonacciMass.rho crossingCoefficient A₁ A₂ A₃
    push_cast
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right h crossingCoefficient_nonneg

theorem weighted_crossing_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n, primaryAtom d*crossingWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*crossingCoefficient)) := by
  have h₁ := weightedRamp_lim (K:=100) (L:=12) A₁_pos (by norm_num) (by norm_num [A₁,b,c]) D
  have h₂ := weightedRamp_lim (K:=100) (L:=24) A₂_pos (by norm_num) (by norm_num [A₂,a,FibonacciSpacing.Numeric.e]) D
  have h₃ := weightedRamp_lim (K:=100) (L:=8) A₃_pos (by norm_num) (by norm_num [A₃,a,v]) D
  have h := ((h₁.const_mul 6).add (h₂.const_mul (1/2:ℝ))).add (h₃.const_mul 2)
  have he : 6*(MeasureScout.Density.c*12^2*A₁^3/3) +
      (1/2:ℝ)*(MeasureScout.Density.c*24^2*A₂^3/3) +
      2*(MeasureScout.Density.c*8^2*A₃^3/3) = MeasureScout.Density.c*crossingCoefficient := by
    unfold crossingCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change 6*(weightedRamp A₁ 12 100 D n/(n:ℝ)^3) +
    (1/2:ℝ)*(weightedRamp A₂ 24 100 D n/(n:ℝ)^3) +
    2*(weightedRamp A₃ 8 100 D n/(n:ℝ)^3) =
      (∑ d ∈ ranks D n,primaryAtom d*crossingWeight n d)/(n:ℝ)^3
  have hs : (∑ d ∈ ranks D n,primaryAtom d*crossingWeight n d) =
      6*weightedRamp A₁ 12 100 D n+(1/2:ℝ)*weightedRamp A₂ 24 100 D n+
        2*weightedRamp A₃ 8 100 D n := by
    unfold ranks weightedRamp
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun d _ => by unfold crossingWeight; ring
  rw [hs]
  ring

theorem rank_cap_loss_vanish (C : ℕ) :
    Tendsto (fun n : ℕ => (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3) atTop (𝓝 0) := by
  have hP := prefix_floor_ratio (A:=100) (L:=1) (by norm_num) (by norm_num)
  have hp : Tendsto (fun n : ℕ => rankPrefix (100*n)/(n:ℝ)^2) atTop
      (𝓝 (MeasureScout.Density.c*(1*100)^2)) := by
    have he (n : ℕ) : rampCut 100 1 n = 100*n := by
      unfold rampCut
      have h : ((100*n:ℕ):ℝ) = 100*(n:ℝ) := by norm_num
      rw [one_mul,← h,Nat.floor_natCast]
    simpa only [he] using hP
  have hh := (hp.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))).const_mul (C:ℝ)
  simp only [mul_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  change (C:ℝ)*(rankPrefix (100*n)/(n:ℝ)^2*(1/(n:ℝ))) =
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3
  ring

theorem crossing_prior_lower (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, crossingWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)-ε ≤ (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_crossing_lim D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)-ε < MeasureScout.Density.c*crossingCoefficient := by
    linarith [prior_le_limit]
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*crossingWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*crossingWeight n d) -
      (C:ℝ)*∑ d ∈ ranks D n,primaryAtom d ≤ ∑ d ∈ ranks D n,primaryAtom d*(ell d:ℝ) := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro d hd
    rw [mul_comm (C:ℝ),← mul_sub]
    exact mul_le_mul_of_nonneg_left (hEll d hd) (primaryAtom_nonneg d)
  have hcap : ∑ d ∈ ranks D n,primaryAtom d ≤ rankPrefix (100*n) := by
    rw [prefix_eq]
    apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => primaryAtom_nonneg d)
    intro d hd
    obtain ⟨hd1,hd2⟩ := mem_Ioc.mp hd
    exact mem_Ioc.mpr ⟨(Nat.zero_le D).trans_lt hd1,hd2⟩
  have hh := mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α:=ℝ) C)
  linarith

theorem crossing_prior_from_counts (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ Ioc D (100*n),
        6*max 0 ((n:ℝ)*A₁-(d:ℝ)/12)+(1/2:ℝ)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24)+
          2*max 0 ((n:ℝ)*A₃-(d:ℝ)/8)-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)-ε ≤ (∑ d ∈ Ioc D (100*n), primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 :=
  crossing_prior_lower D C hε

end FibonacciMassCross
