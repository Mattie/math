module

public import LambertGap.UnequalPanel
public import LambertGap.TotientMean

@[expose] public section

/-! Certified upper sums for the totient-weighted pole profile. -/
namespace LambertGap.UnequalCutoff

open Filter Finset
open scoped Topology

structure PolePanel where
  right : ℚ
  branch : PoleBranch

def areaUnits : ℕ := 10^12

def Affine.weightedArea (f : Affine) (l r : ℚ) : ℚ :=
  f.slope * (r^3-l^3)/3 + f.intercept * (r^2-l^2)/2

/-- Check that the panels cover the full interval and round each area upwards. -/
def checkedArea (l r : ℚ) : List PolePanel → Option ℤ
  | [] => if l = r then some 0 else none
  | p :: rest => if 0 < l ∧ l ≤ p.right then do
      let f ← p.branch.line l p.right
      let tail ← checkedArea p.right r rest
      pure (⌈(areaUnits : ℚ)*f.weightedArea l p.right⌉ + tail)
    else none

noncomputable def polePanelSum (l r : ℝ) (N : ℕ) : ℝ :=
  (∑ k ∈ Ioc ⌊l*N⌋₊ ⌊r*N⌋₊, (k.totient : ℝ)*unequalPoleProfile ((k : ℝ)/N))/(N : ℝ)^2

private noncomputable def affinePanelSum (l r : ℝ) (f : Affine) (N : ℕ) : ℝ :=
  (∑ k ∈ Ioc ⌊l*N⌋₊ ⌊r*N⌋₊, (k.totient : ℝ)*f.real ((k : ℝ)/N))/(N : ℝ)^2

theorem polePanelSum_add {l m r : ℝ} (hlm : l ≤ m) (hmr : m ≤ r) (N : ℕ) :
    polePanelSum l m N + polePanelSum m r N = polePanelSum l r N := by
  unfold polePanelSum
  rw [← add_div, sum_Ioc_consecutive _ (Nat.floor_mono (by gcongr))
    (Nat.floor_mono (by gcongr))]

private theorem polePanelSum_le_affinePanelSum {l r : ℚ} {b : PoleBranch} {f : Affine}
    (hl : 0 < l) (hlr : l ≤ r) (hf : b.line l r = some f) {N : ℕ} (hN : 0 < N) :
    polePanelSum l r N ≤ affinePanelSum l r f N := by
  unfold polePanelSum affinePanelSum
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro k hk
  obtain ⟨hk₁, hk₂⟩ := mem_Ioc.mp hk
  have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hl.le.trans hlr
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h₁ : (l : ℝ) < (k : ℝ)/N := by
    rw [lt_div_iff₀ hN', ← Nat.floor_lt (by positivity)]
    exact hk₁
  have h₂ : (k : ℝ)/N ≤ (r : ℝ) := by
    rw [div_le_iff₀ hN']
    exact (Nat.cast_le.mpr hk₂).trans (Nat.floor_le (by positivity))
  exact mul_le_mul_of_nonneg_left (b.le_line hf (hl'.trans h₁) ⟨h₁.le,h₂⟩) (by positivity)

private theorem tendsto_affinePanelSum {l r : ℚ} (hl : 0 ≤ l) (hlr : l ≤ r) (f : Affine) :
    Tendsto (affinePanelSum l r f) atTop (𝓝 (6/Real.pi^2 * (f.weightedArea l r : ℝ))) := by
  have h := tendsto_totient_affine_panel (by exact_mod_cast hl : (0 : ℝ) ≤ (l : ℝ))
    (by exact_mod_cast hlr : (l : ℝ) ≤ (r : ℝ)) (f.slope : ℝ) (f.intercept : ℝ)
  have harea : 6/Real.pi^2 * (f.weightedArea l r : ℝ) =
      (f.slope : ℝ) * (2/Real.pi^2*((r : ℝ)^3-(l : ℝ)^3)) +
      (f.intercept : ℝ) * (3/Real.pi^2*((r : ℝ)^2-(l : ℝ)^2)) := by
    simp only [Affine.weightedArea, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub,
      Rat.cast_pow, Rat.cast_ofNat]
    field_simp [Real.pi_ne_zero]
    ring
  rw [harea]
  exact h

private theorem le_rounded_area (l r : ℚ) (f : Affine) :
    (f.weightedArea l r : ℝ) ≤ (⌈(areaUnits : ℚ)*f.weightedArea l r⌉ : ℝ)/(areaUnits : ℝ) := by
  have h : f.weightedArea l r ≤ (⌈(areaUnits : ℚ)*f.weightedArea l r⌉ : ℚ)/(areaUnits : ℚ) := by
    apply (le_div_iff₀ (by norm_num [areaUnits])).mpr
    rw [mul_comm]
    exact Int.le_ceil _
  exact_mod_cast h

theorem checkedArea_sound (ps : List PolePanel) {l r : ℚ} {B : ℤ}
    (h : checkedArea l r ps = some B) :
    l ≤ r ∧ ∃ majorant : ℕ → ℝ, ∃ limit : ℝ,
      (∀ᶠ N in atTop, polePanelSum l r N ≤ majorant N) ∧
      Tendsto majorant atTop (𝓝 limit) ∧ limit ≤ 6/Real.pi^2*((B : ℝ)/(areaUnits : ℝ)) := by
  induction ps generalizing l B with
  | nil =>
    simp only [checkedArea] at h
    split at h
    · subst r
      cases h
      refine ⟨le_rfl, fun _ => 0, 0, ?_, tendsto_const_nhds, by simp⟩
      exact Eventually.of_forall (fun N => by simp [polePanelSum])
    · cases h
  | cons p ps ih =>
    simp only [checkedArea] at h
    split at h
    · rename_i hpanel
      obtain ⟨f, hf, hb⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, he⟩ := Option.bind_eq_some_iff.mp hb
      change some (⌈(areaUnits : ℚ)*f.weightedArea l p.right⌉ + A) = some B at he
      cases he
      obtain ⟨hr, g, L, hg, ht, hL⟩ := ih hA
      have hlr : (l : ℝ) ≤ (p.right : ℝ) := by exact_mod_cast hpanel.2
      have hrr : (p.right : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      refine ⟨hpanel.2.trans hr, fun N => affinePanelSum l p.right f N + g N,
        6/Real.pi^2*(f.weightedArea l p.right : ℝ)+L, ?_,
        (tendsto_affinePanelSum hpanel.1.le hpanel.2 f).add ht, ?_⟩
      · filter_upwards [hg, eventually_gt_atTop (0 : ℕ)] with N hN hn
        rw [← polePanelSum_add hlr hrr]
        exact add_le_add (polePanelSum_le_affinePanelSum hpanel.1 hpanel.2 hf hn) hN
      · push_cast
        rw [add_div, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_rounded_area _ _ _) (by positivity)) hL
    · cases h

end LambertGap.UnequalCutoff
