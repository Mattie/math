module

public import MassCross

@[expose] public section

/- Two exterior families. A charge is possible when the nearer radius is
beyond the 8+ cutoff and the farther is still within the 6+ cutoff. -/
noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric

def A₄ : ℝ := ((b-a:ℚ):ℝ)
def exteriorWeight (n d : ℕ) := crossingWeight n d + 4*rankRamp A₄ 24 n d
def exteriorCoefficient : ℝ := crossingCoefficient + 768*A₄^3

theorem A₄_pos : 0 < A₄ := by norm_num [A₄,b,a]

theorem exterior_le_limit :
    (prior:ℝ)+(supplement:ℝ) ≤ MeasureScout.Density.c*exteriorCoefficient := by
  have hs : (supplement:ℝ) = (FibonacciMass.rho:ℝ)*(768*A₄^3) := by
    unfold supplement A₄ FibonacciMass.rho
    push_cast
    ring
  rw [hs,exteriorCoefficient,mul_add]
  exact add_le_add prior_le_limit
    (mul_le_mul_of_nonneg_right FibonacciMass.rho_le
      (mul_nonneg (by norm_num) (pow_nonneg A₄_pos.le _)))

theorem weighted_exterior_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n, primaryAtom d*exteriorWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*exteriorCoefficient)) := by
  have h₄ := weightedRamp_lim (K:=100) (L:=24) A₄_pos (by norm_num) (by norm_num [A₄,b,a]) D
  have h := (weighted_crossing_lim D).add (h₄.const_mul 4)
  have he : MeasureScout.Density.c*crossingCoefficient +
      4*(MeasureScout.Density.c*24^2*A₄^3/3) = MeasureScout.Density.c*exteriorCoefficient := by
    unfold exteriorCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (∑ d ∈ ranks D n,primaryAtom d*crossingWeight n d)/(n:ℝ)^3 +
    4*(weightedRamp A₄ 24 100 D n/(n:ℝ)^3) =
      (∑ d ∈ ranks D n,primaryAtom d*exteriorWeight n d)/(n:ℝ)^3
  rw [← mul_div_assoc,← add_div]
  congr 1
  unfold ranks weightedRamp
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by unfold exteriorWeight; ring

theorem exterior_prior_lower (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, exteriorWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)-ε ≤ (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_exterior_lim D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)-ε < MeasureScout.Density.c*exteriorCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) exterior_le_limit
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*exteriorWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*exteriorWeight n d) -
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
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α:=ℝ) C)) _).trans hsum

theorem exterior_prior_from_counts (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ Ioc D (100*n),
        6*max 0 ((n:ℝ)*A₁-(d:ℝ)/12)+(1/2:ℝ)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24)+
          2*max 0 ((n:ℝ)*A₃-(d:ℝ)/8)+4*max 0 ((n:ℝ)*A₄-(d:ℝ)/24)-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)-ε ≤
        (∑ d ∈ Ioc D (100*n), primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 :=
  exterior_prior_lower D C hε

end FibonacciMassCross
