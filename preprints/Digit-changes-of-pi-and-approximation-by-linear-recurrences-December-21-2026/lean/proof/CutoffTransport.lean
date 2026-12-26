import CutoffCofinal
import GrowthFinal

open Filter
open scoped Topology

namespace PiClose

noncomputable section

/-- Diagonal extraction keeps the selected bases at their original
lattice cutoffs. -/
theorem cutoff_extract {G : ℕ → ℝ} {L : ℕ} {C : ℝ} (hL : 0 < L)
    (h : ∀ ε > 0, ∃ᶠ n : ℕ in atTop, G n ≤ C+ε) :
    ∃ n : ℕ → ℕ, Tendsto (fun j => (n j : ℝ) / L) atTop atTop ∧
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop, G (n j) ≤ C+ε := by
  classical
  have hex (j : ℕ) : ∃ n ≥ j, G n ≤ C + 1/((j : ℝ)+1) :=
    (h _ (by positivity)).forall_exists_of_atTop j
  choose n hn hG using hex
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hr : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  refine ⟨n, ?_, ?_⟩
  · exact hr.atTop_div_const (by positivity)
  · intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε] with j hj
    linarith [hG j]

namespace Run

variable {a d D : ℝ}

def GrowthFamily (r : Run a d D) :=
  ∀ w : Set.Icc (r.W.κ : ℚ) r.W.w₀, ∀ H : ℚ,
    MeanCutoffBasis (meanFullJet (K := r.W.K) r.growthDirection)
      r.growthFullV (r.growthFullW w.val) H

theorem GrowthInterpolation.exists_growthFamily {r : Run a d D} (hI : r.GrowthInterpolation) :
    Nonempty r.GrowthFamily := by
  obtain ⟨b⟩ := hI.exists_basis_on
  exact ⟨fun w => b w.val w.property.1 w.property.2⟩

def GrowthFamily.initial {r : Run a d D} (b : r.GrowthFamily)
    (hI : r.GrowthInterpolation) (H : ℚ) :
    MeanCutoffBasis (meanFullJet (K := r.W.K) r.growthDirection)
      r.growthFullV (r.growthFullW (r.W.κ : ℚ)) H :=
  b ⟨r.W.κ, le_rfl, hI.endpoint⟩ H

def GrowthFamily.final {r : Run a d D} (b : r.GrowthFamily)
    (hI : r.GrowthInterpolation) (H : ℚ) : r.GrowthBasis H :=
  b ⟨r.W.w₀,hI.endpoint,le_rfl⟩ H

def growthInitialDegree (r : Run a d D) (E : ℝ) : ℝ :=
  (1 + r.M * r.growthLambdaOrd * (1+E))/(r.M+2)

theorem growthDegree_eq_initial_add (r : Run a d D) (E : ℝ) :
    r.growthDegree E = r.growthInitialDegree E +
      (r.M+1)/(r.M+2) * (r.W.cFull r.W.w₀ - r.W.cFull (r.W.κ : ℚ)) := by
  rw [r.growth_cFull, r.growth_cFull]
  unfold growthDegree growthInitialDegree
  ring

theorem growth_transport {r : Run a d D} (hI : r.GrowthInterpolation)
    (b : r.GrowthFamily) {ι : Type*} {l : Filter ι} (H : ι → ℚ)
    (hH : Tendsto (fun j => (H j : ℝ)) l atTop)
    {E : ℝ}
    (hG : ∀ ε > 0, ∀ᶠ j in l, meanDegree (b.initial hI (H j)) ≤ r.growthInitialDegree E + ε) :
    ∀ ε > 0, ∀ᶠ j in l, meanDegree (b.final hI (H j)) ≤ r.growthDegree E + ε := by
  intro ε hε
  have hκ : 0 < (r.W.κ : ℚ) := by exact_mod_cast hI.κ_pos
  have hκR : 0 < r.k := by change 0 < (r.W.κ : ℝ); exact_mod_cast hI.κ_pos
  have hw : 0 < r.W.w₀ := hκ.trans_le hI.endpoint
  have ht := meanDegree_transport_rpow hκ hI.endpoint b hH hI.K_pos r.W.xCast_pos
    hI.fullV_pos r.growthSlopeFactor_pos hI.full_meanSlope (half_pos hε)
  rw [← r.growth_cFull_eq_meanSlope hκR hw, ← r.growth_cFull_eq_meanSlope hκR hκ] at ht
  filter_upwards [ht, hG (ε/2) (half_pos hε)] with j hj hgj
  change meanDegree (b.final hI (H j)) - meanDegree (b.initial hI (H j)) ≤ _ at hj
  rw [r.growthDegree_eq_initial_add]
  unfold M
  linarith

theorem growth_transport_lattice {r : Run a d D} (hI : r.GrowthInterpolation)
    (b : r.GrowthFamily) {L : ℕ} (hL : 0 < L) {E : ℝ}
    (hG : ∀ ε > 0, ∃ᶠ n : ℕ in atTop,
      meanDegree (b.initial hI ((n : ℚ)/L)) ≤ r.growthInitialDegree E + ε) :
    ∃ H : ℕ → ℚ, Tendsto (fun j => (H j : ℝ)) atTop atTop ∧
      ∀ ε > 0, ∀ᶠ j in atTop, meanDegree (b.final hI (H j)) ≤ r.growthDegree E + ε := by
  obtain ⟨n, hn, hG⟩ := cutoff_extract hL hG
  let H (j : ℕ) : ℚ := (n j : ℚ)/L
  have hH : Tendsto (fun j => (H j : ℝ)) atTop atTop := by simpa [H] using hn
  exact ⟨H, hH, growth_transport hI b H hH hG⟩

end Run

end

end PiClose

#print axioms PiClose.Run.growth_transport_lattice
