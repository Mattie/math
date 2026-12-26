import OrdinaryBounds
import OrdinaryTuple

namespace PiClose
open Real Filter OAI.PiExponent
open scoped Topology

def OrdinaryRationalCofinal {m : ℕ} (t : ℝ) (a : Fin m → ℚ) : Prop :=
  JoinedCofinalMinors (ordinaryK m t) (ordinaryKappa m t) (ordinaryK m t)
    (fun i => ordinaryU m t * upperRoundedWeights (fun j => (a j).den) i)
    (upperRoundedWeights (fun i => (a i).den))
    (fun i => approximatePeriod (a i).num (a i).den) 2
    (1 + 30 * t * log ((m : ℝ) + 1) / m) (2 / ((m : ℝ) + 2))

/-- The common-minor input still required after the determinant bounds. -/
def OrdinaryMinorProvider : Prop :=
  ∀ {m : ℕ} {x : ℝ}, 1 < x → OrdinaryRegular (m : ℝ) (ordinaryT m x) →
    ∀ a : Fin m → ℚ, (∀ i, OrdinaryApprox (1 / x) (a i)) →
      (∀ i, (m : ℝ)^2 ≤ log (a i).den) → StrictMono (fun i => (a i).den) →
      OrdinaryRationalCofinal (ordinaryT m x) a

theorem ordinary_approximation_precision {m : ℕ} {x : ℝ} (hx : 1 < x)
    (hr : OrdinaryRegular (m : ℝ) (ordinaryT m x)) {a : ℚ}
    (ha : OrdinaryApprox (1 / x) a) :
    |π - (a.num : ℝ) / a.den| ≤ (a.den : ℝ) ^ (-(1 + exp (ordinaryT m x))) := by
  have hlog := hr.log_m_succ_ge_one
  have hm := hr.m_pos
  have htp := (ordinary_rho_bounds (m : ℝ) x).2.2
  have hpad : 0 ≤ 4 * log ((m : ℝ) + 1) / m := by positivity
  have ht : ordinaryT m x ≤ log (1 + 1 / x) := by
    unfold ordinaryLogTarget at htp
    linarith
  have hV := Real.exp_le_exp.mpr ht
  rw [Real.exp_log (by positivity)] at hV
  rw [← Rat.cast_def]
  exact ha.2.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast a.den_pos) (by linarith))

theorem ordinary_tail_inverse_of_cofinal (provider : OrdinaryMinorProvider)
    {D : ℝ} (hD : 4 < D) :
    ∀ᶠ x : ℝ in atTop, (OrdinaryTail D (1 / x)).ncard < ordinaryBudget D (1 / x) := by
  have hD₀ : 0 < D := by linarith
  filter_upwards [ordinary_scalar_contradiction hD, ordinary_regular_eventually hD₀,
    (tendsto_atTop.mp (ordinary_m_div_sq_atTop hD₀)) 1, eventually_gt_atTop (1 : ℝ)]
    with x hfail hreg hM hx
  let m := ordinaryBudget D (1 / x)
  let t := ordinaryT (m : ℝ) x
  have hxp : 0 < x := zero_lt_one.trans hx
  have hm : 0 < (m : ℝ) := hreg.m_pos
  have hM₁ : x^2 ≤ (m : ℝ) := by
    simpa only [ordinaryM, m, one_mul] using (le_div_iff₀ (show 0 < x^2 by positivity)).mp hM
  have hp : 0 < 1/x := one_div_pos.mpr hxp
  have hple : 1/x ≤ 1 := (div_le_one hxp).mpr hx.le
  have hgap : log 2 < (1/x) * (m : ℝ)^2 := by
    rw [one_div_mul_eq_div]
    have hm₁ : 1 ≤ (m : ℝ) := (show (1 : ℝ) ≤ 16 by norm_num).trans hreg.m_large
    have hxm : x ≤ (m : ℝ) := (show x ≤ x^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) hxp.le]).trans hM₁
    have hm₂ : (m : ℝ) ≤ (m : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm₁) hm.le]
    have hp := (le_div_iff₀ hxp).mpr (show (1 : ℝ) * x ≤ (m : ℝ)^2 by simpa using hxm.trans hm₂)
    exact (Real.log_two_lt_d9.trans (by norm_num : (0.6931471808 : ℝ) < 1)).trans_le hp
  by_contra! hc
  obtain ⟨a, ha, hinc⟩ := ordinary_tail_tuple hp hple hgap hc
  have hminors := provider hx hreg a (fun i => (ha i).1) (fun i => (ha i).2) hinc
  have hq (i) : 1 ≤ (a i).den := (show 1 ≤ 2 by norm_num).trans (ha i).1.1
  have hh (i) : (m : ℝ)^2 ≤ upperRoundedWeights (fun j => (a j).den) i :=
    (ha i).2.trans (Nat.le_ceil _)
  have happrox (i) := ordinary_approximation_precision hx hreg (ha i).1
  have hbound := ordinary_joined_bound hreg (fun i => (a i).num) (fun i => (a i).den)
    hq hh happrox hminors
  exact hfail.not_ge hbound

theorem ordinary_rational_count_of_cofinal (provider : OrdinaryMinorProvider)
    {C : ℝ} (hC : 4 < C) :
    ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, (OrdinarySet ε).Finite ∧
      ((OrdinarySet ε).ncard : ℝ) ≤ C * ordinaryScale ε := by
  apply ordinary_rational_count_of_tail _ hC
  intro D hD
  have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually (ordinary_tail_inverse_of_cofinal provider hD)
  simpa only [Function.comp_apply, one_div, inv_inv] using h

#print axioms ordinary_rational_count_of_cofinal

end PiClose
