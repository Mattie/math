module

public import MassExterior

@[expose] public section

/- The integral phases continue to the middle of the fourth crossing.
The smaller of the two window caps gives a difference of two ramps. -/
noncomputable section

namespace FibonacciMassCross
open Finset Filter Topology FibonacciPrimary
open FibonacciSpacing.Numeric

def A₅ : ℝ := ((a+c:ℚ):ℝ)
def middleWeight (n d : ℕ) :=
  exteriorWeight n d + (3/2:ℝ)*rankRamp A₅ 8 n d - (3/2:ℝ)*rankRamp a 24 n d
def middleCoefficient : ℝ := exteriorCoefficient + (32*A₅^3 - 288*(a:ℝ)^3)

theorem middle_le_limit :
    (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ) ≤ MeasureScout.Density.c*middleCoefficient := by
  have hs : (middleBonus:ℝ) = (FibonacciMass.rho:ℝ)*(32*A₅^3 - 288*(a:ℝ)^3) := by
    unfold middleBonus A₅ FibonacciMass.rho
    push_cast
    ring
  rw [hs,middleCoefficient,mul_add]
  exact add_le_add exterior_le_limit
    (mul_le_mul_of_nonneg_right FibonacciMass.rho_le (by norm_num [A₅,a,c]))

theorem weighted_middle_lim (D : ℕ) :
    Tendsto (fun n : ℕ => (∑ d ∈ ranks D n, primaryAtom d*middleWeight n d)/(n:ℝ)^3)
      atTop (𝓝 (MeasureScout.Density.c*middleCoefficient)) := by
  have h₅ := weightedRamp_lim (K:=100) (A:=A₅) (L:=8) (by norm_num [A₅,a,c])
    (by norm_num) (by norm_num [A₅,a,c]) D
  have h₆ := weightedRamp_lim (K:=100) (A:=(a:ℝ)) (L:=24) (by norm_num [a])
    (by norm_num) (by norm_num [a]) D
  have h := ((weighted_exterior_lim D).add (h₅.const_mul (3/2:ℝ))).sub (h₆.const_mul (3/2:ℝ))
  have he : MeasureScout.Density.c*exteriorCoefficient +
      (3/2:ℝ)*(MeasureScout.Density.c*8^2*A₅^3/3) -
      (3/2:ℝ)*(MeasureScout.Density.c*24^2*(a:ℝ)^3/3) = MeasureScout.Density.c*middleCoefficient := by
    unfold middleCoefficient
    ring
  rw [he] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (∑ d ∈ ranks D n,primaryAtom d*exteriorWeight n d)/(n:ℝ)^3 +
    (3/2:ℝ)*(weightedRamp A₅ 8 100 D n/(n:ℝ)^3) -
    (3/2:ℝ)*(weightedRamp (a:ℝ) 24 100 D n/(n:ℝ)^3) =
      (∑ d ∈ ranks D n,primaryAtom d*middleWeight n d)/(n:ℝ)^3
  rw [← mul_div_assoc,← add_div,← mul_div_assoc,← sub_div]
  congr 1
  unfold ranks weightedRamp
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by unfold middleWeight; ring

theorem middle_prior_lower (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ ranks D n, middleWeight n d-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)-ε ≤ (∑ d ∈ ranks D n, primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 := by
  have h := (weighted_middle_lim D).sub (rank_cap_loss_vanish C)
  rw [sub_zero] at h
  have hs : (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)-ε < MeasureScout.Density.c*middleCoefficient :=
    lt_of_lt_of_le (sub_lt_self _ hε) middle_le_limit
  filter_upwards [h.eventually (lt_mem_nhds hs)] with n hn ell hEll
  apply hn.le.trans
  change (∑ d ∈ ranks D n,primaryAtom d*middleWeight n d)/(n:ℝ)^3 -
    (C:ℝ)*rankPrefix (100*n)/(n:ℝ)^3 ≤ _
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ ranks D n,primaryAtom d*middleWeight n d) -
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

theorem middle_prior_from_counts (D C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ell : ℕ → ℕ,
      (∀ d ∈ Ioc D (100*n),
        6*max 0 ((n:ℝ)*A₁-(d:ℝ)/12)+(1/2:ℝ)*max 0 ((n:ℝ)*A₂-(d:ℝ)/24)+
          2*max 0 ((n:ℝ)*A₃-(d:ℝ)/8)+4*max 0 ((n:ℝ)*A₄-(d:ℝ)/24)+
          (3/2:ℝ)*max 0 ((n:ℝ)*A₅-(d:ℝ)/8)-(3/2:ℝ)*max 0 ((n:ℝ)*(a:ℝ)-(d:ℝ)/24)-(C:ℝ) ≤ (ell d:ℝ)) →
      (prior:ℝ)+(supplement:ℝ)+(middleBonus:ℝ)-ε ≤
        (∑ d ∈ Ioc D (100*n), primaryAtom d*(ell d:ℝ))/(n:ℝ)^3 :=
  middle_prior_lower D C hε

end FibonacciMassCross
