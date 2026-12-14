module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

@[expose] public section

open scoped Topology
namespace Multiplicity

variable {K : Type*} [NormedField K] {f : PowerSeries K} {r s : ℝ} {i j : ℕ}

noncomputable def weight (f : PowerSeries K) (r : ℝ) (i : ℕ) : ℝ :=
  ‖PowerSeries.coeff i f‖ * r ^ i

def ConvergesOn (f : PowerSeries K) (r : ℝ) : Prop :=
  Filter.Tendsto (weight f r) Filter.atTop (𝓝 0)

structure Last (f : PowerSeries K) (r : ℝ) (i : ℕ) : Prop where
  pos : 0 < weight f r i
  le : ∀ j, weight f r j ≤ weight f r i
  strict : ∀ j, i < j → weight f r j < weight f r i

theorem Last.unique (hi : Last f r i) (hj : Last f r j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((hi.strict j h).not_ge (hj.le i))
  · exact h
  · exact False.elim ((hj.strict i h).not_ge (hi.le j))

theorem weight_scale (f : PowerSeries K) (i : ℕ) (hr : 0 < r) (s : ℝ) :
    weight f s i = weight f r i * (s / r) ^ i := by
  rw [weight, weight, mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr.ne']

theorem Last.mono (hi : Last f r i) (hj : Last f s j) (hr : 0 < r) (hrs : r ≤ s) :
    i ≤ j := by
  by_contra! h
  have hq : 1 ≤ s / r := (one_le_div hr).mpr hrs
  apply (hj.strict i h).not_ge
  rw [weight_scale f j hr s, weight_scale f i hr s]
  exact mul_le_mul (hi.le j) (pow_le_pow_right₀ hq h.le)
    (pow_nonneg (zero_le_one.trans hq) _) hi.pos.le

theorem Last.growth {ρ : ℝ} (hi : Last f ρ i) (hj : Last f s j)
    (hr : 0 < r) (hrρ : r ≤ ρ) (hρs : ρ ≤ s) {k : ℕ} (hk : Last f r k) :
    weight f ρ i ≤ weight f r k * (ρ / r) ^ j := by
  rw [weight_scale f i hr ρ]
  have hq := (one_le_div hr).mpr hrρ
  exact mul_le_mul (hk.le i) (pow_le_pow_right₀ hq (hi.mono hj (hr.trans_le hrρ) hρs))
    (pow_nonneg (zero_le_one.trans hq) _) hk.pos.le

open Filter in
theorem ConvergesOn.exists_last (hf : ConvergesOn f r) (hne : f ≠ 0) (hr : 0 < r) :
    ∃ i, Last f r i := by
  obtain ⟨a, ha⟩ : ∃ a, PowerSeries.coeff a f ≠ 0 := by
    by_contra! h
    apply hne
    ext i
    simp [h]
  have hp : 0 < weight f r a := mul_pos (norm_pos_iff.mpr ha) (pow_pos hr _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds hp))
  have haN : a ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_not_ge fun h => (lt_irrefl _ (hN a h)))
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image (Finset.range N) (weight f r) ⟨a, haN⟩
  have hab := hb a haN
  have hall : ∀ j, weight f r j ≤ weight f r b := by
    intro j
    rcases lt_or_ge j N with hj | hj
    · exact hb j (Finset.mem_range.mpr hj)
    · exact (hN j hj).le.trans hab
  classical
  let T := (Finset.range N).filter fun j => weight f r j = weight f r b
  have ht : T.Nonempty := ⟨b, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_not_ge fun h => (hN b h).not_ge hab), rfl⟩⟩
  have he := (Finset.mem_filter.mp (T.max'_mem ht)).2
  refine ⟨T.max' ht, he.symm ▸ hp.trans_le hab, ?_, ?_⟩
  · intro j
    rw [he]
    exact hall j
  · intro j hj
    rw [he]
    refine lt_of_le_of_ne (hall j) fun h => hj.not_ge (T.le_max' j ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_not_ge fun h' =>
      (hN j h').not_ge (hab.trans h.ge)), h⟩

end Multiplicity
