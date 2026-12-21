module

public import CleanEntries
public import Arithmetic
public import WindowScale

@[expose] public section

open Filter MeasureScout FibonacciSpacing FibonacciPrimary
open scoped goldenRatio Topology

namespace FibFrame.Gates

open Packed

theorem sample_multiplier_cost :
    ∃ D : ℝ, D+193/4 < (Numeric.H:ℝ) ∧ D-49 < -(Numeric.E:ℝ) ∧
      ∀ᶠ m : ℕ in atTop, (multiplier m:ℝ) ≤ phiExp (D*(m:ℝ)^2) := by
  have hC := Enclosure.C_bounds.2
  let D : ℝ := 13.78197518734560185
  have hCD : Savings.C < D := hC.trans (by norm_num [D])
  refine ⟨D,by norm_num [D,Numeric.H],by norm_num [D,Numeric.E,Numeric.H],?_⟩
  filter_upwards [multiplier_limit.eventually (eventually_lt_nhds hCD), eventually_gt_atTop (0:ℕ)] with m hm hm0
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hs : lg (multiplier m) ≤ D*(m:ℝ)^2 :=
    ((div_lt_iff₀ (sq_pos_of_pos hm')).mp hm).le
  have h := phiExp_mono hs
  have he := phiExp_lg_pos (x := (multiplier m:ℚ)) (by exact_mod_cast multiplier_pos m)
  push_cast at he
  exact he ▸ h

theorem sample_frame_cost :
    ∀ᶠ m : ℕ in atTop, 2 ∣ m → ∀ i ≤ 1,
      (multiplier m:ℝ)*|(Q (6*m) (m/2) (m+i):ℝ)| ≤ phiExp ((Numeric.H:ℝ)*(m:ℝ)^2) ∧
      (multiplier m:ℝ)*|err (6*m) (m/2) (m+i)| ≤ phiExp (-(Numeric.E:ℝ)*(m:ℝ)^2) := by
  obtain ⟨D,hD₁,hD₂,hD⟩ := sample_multiplier_cost
  let Δ := min ((Numeric.H:ℝ)-(D+193/4)) (49-(Numeric.E:ℝ)-D)
  have hΔ : 0 < Δ := lt_min (by linarith) (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (2029/Δ)
  filter_upwards [hD,eventually_ge_atTop N,eventually_ge_atTop (4:ℕ)] with m hM hmN hm4 hm i hi
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast ((by decide : 1 ≤ 4).trans hm4)
  have hmN' : (N:ℝ) ≤ m := by exact_mod_cast hmN
  have hgap := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hΔ).mp (hN.trans_le hmN')).le
    (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
  have hD'₁ : 2029*(m:ℝ) ≤ ((Numeric.H:ℝ)-(D+193/4))*(m:ℝ)^2 := by
    nlinarith only [hgap,mul_le_mul_of_nonneg_right (show Δ ≤ _ from min_le_left _ _) (sq_nonneg (m:ℝ))]
  have hD'₂ : 2029*(m:ℝ) ≤ (49-(Numeric.E:ℝ)-D)*(m:ℝ)^2 := by
    nlinarith only [hgap,mul_le_mul_of_nonneg_right (show Δ ≤ _ from min_le_right _ _) (sq_nonneg (m:ℝ))]
  have hlin : (7:ℝ)*m+1 ≤ phiExp (2000*m) := by
    linarith only [absorb_linear m,(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  have hM0 : 0 ≤ (multiplier m : ℝ) := by positivity
  constructor
  · have hQ := (Q_upper hm hi).trans (mul_le_mul_of_nonneg_right hlin (phiExp_pos _).le)
    refine (mul_le_mul hM hQ (abs_nonneg _) (phiExp_pos _).le).trans ?_
    rw [phiExp_mul,phiExp_mul]
    exact phiExp_mono (by nlinarith only [hD'₁,hm1])
  · refine (mul_le_mul hM (error_upper m i hm hm4) (abs_nonneg _) (phiExp_pos _).le).trans ?_
    rw [phiExp_mul]
    exact phiExp_mono (by nlinarith only [hD'₂,hm1])

theorem sampleHeight_lower {n : ℕ} (i : Grid n) :
    (Numeric.f:ℝ)*(n:ℝ) ≤ sampleHeight i := by
  have h := Nat.le_ceil ((Numeric.f:ℝ)*(n:ℝ)/2)
  have h' : (gridStart n:ℝ) ≤ (sampleAt i:ℝ) := by
    exact_mod_cast (Nat.le_add_right (gridStart n) i.val)
  unfold sampleHeight
  push_cast
  change (Numeric.f:ℝ)*n/2 ≤ (gridStart n:ℝ) at h
  linarith

theorem sampleAt_eventually_ge (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Grid n, M ≤ sampleAt i := by
  filter_upwards [eventually_ge_atTop (4*M)] with n hn i
  have h := sampleHeight_lower i
  have hf : (1/2:ℝ) ≤ Numeric.f := by norm_num [Numeric.f,Numeric.l]
  have hN : 4*(M:ℝ) ≤ n := by exact_mod_cast hn
  unfold sampleHeight at h
  push_cast at h
  exact_mod_cast (show (M:ℝ) ≤ sampleAt i by
    linarith only [h,hN,mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg n : 0 ≤ (n:ℝ))])

theorem sampleAt_even_eventually (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Grid n, M ≤ 2*sampleAt i := by
  filter_upwards [sampleAt_eventually_ge M] with n hn i
  exact (hn i).trans (by omega)

end FibFrame.Gates
