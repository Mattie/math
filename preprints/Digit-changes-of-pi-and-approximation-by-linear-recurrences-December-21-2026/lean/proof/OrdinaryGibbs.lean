import OrdinaryInitial
import MeanGibbsCenter

namespace PiClose
open Real Filter OAI.PiExponent
open scoped Topology BigOperators

theorem ordinary_initial_mean_of_trial_cost
    (trial : ∀ {m K : ℕ} {r : Fin m → ℂ} {v X : Fin m → ℚ} {κ H : ℚ},
      (bo : ∀ T : ℚ, MeanCutoffBasis (meanOrdinaryJet (K := K) r) v X T) →
      (∀ i, 0 < v i) → 0 < κ →
      ∀ [Fintype (JetRows K (Fin.cases κ v) H)]
        (b : MeanCutoffBasis (meanFullJet (K := K) r) (Fin.cases κ v) (Fin.cases κ X) H),
        (∑ i ∈ b.columns, jetWeight (Fin.cases κ X) i.exponent) ≤
          ∑ i ∈ meanTrialFinset bo κ H, jetWeight (Fin.cases κ X) i.exponent) :
    OrdinaryInitialMeanProvider := by
  classical
  unfold OrdinaryInitialMeanProvider
  intro m x h a hheight
  dsimp only
  intro ho _ b
  let t := ordinaryT (m : ℝ) x
  let K := ordinaryK m t
  let r := fun i => approximatePeriod (a i).num (a i).den
  let X := fun i => ordinaryQHeight (a i)
  let v := fun i => ordinaryQU m x * X i
  let κ := ordinaryQKappa m x
  let lam := ordinaryLambdaO m t
  let c := ordinaryAllowanceO m t
  let A := 3 * log ((m : ℝ) + 1) / m
  have hm : 0 < m := by exact_mod_cast h.m_pos
  have hc : 0 < c := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hl : 0 < lam := Real.exp_pos _
  have hκr : (0 : ℝ) < κ := by
    rw [show (κ : ℝ) = ordinaryKappa m t from ordinary_cast_kappa m x]
    exact zero_lt_one.trans_le h.kappa_large
  have hκ : 0 < κ := by exact_mod_cast hκr
  have hU : 0 < ordinaryQU m x := by
    have hu : (0 : ℝ) < ordinaryQU m x := by
      rw [ordinary_cast_U]
      exact ordinary_U_pos h.m_pos.le
    exact_mod_cast hu
  have hX (i : Fin m) : 0 < X i := by
    have hh : (0 : ℝ) < X i := (sq_pos_of_pos h.m_pos).trans_le
      ((hheight i).trans ((Nat.le_ceil _).trans_eq (ordinary_cast_height (a i)).symm))
    exact_mod_cast hh
  have hv (i : Fin m) : 0 < v i := mul_pos hU (hX i)
  obtain ⟨lat⟩ := ordinary_exists_cutoff_lattice hv hκ
  obtain ⟨bo⟩ := ho.exists_basis hv hX
  let d : OrdinaryThermalData m K :=
    ⟨r, X, v, lat.D, lat.u, c, h.K_pos, hX, hv, lat.D_pos, lat.v_eq, hc, ho⟩
  let p (θ : ℝ) := (d.law θ).mass
  let L (θ : ℝ) := lawLogHazard (d.law θ) lam (fun i => (X i : ℝ)) θ
  have hp : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), (∀ a, 0 ≤ p θ a) ∧ Summable (p θ) ∧ ∑' a, p θ a = 1 :=
    Eventually.of_forall fun θ => ⟨fun a => ((d.law θ).pos a).le, (d.law θ).summable, (d.law θ).total⟩
  have hratio (i : Fin m) : (v i : ℝ) / (X i : ℝ) = ordinaryU m t := by
    change ((ordinaryQU m x * X i : ℚ) : ℝ) / (X i : ℝ) = _
    rw [Rat.cast_mul, ordinary_cast_U, mul_div_cancel_right₀]
    exact_mod_cast (hX i).ne'
  have hvol : (∏ i, (d.v i : ℝ)) * lam ^ m = (K : ℝ) * ∏ i, (d.x i : ℝ) := by
    have heq : (fun i : Fin m => (d.v i : ℝ)) = fun i => ordinaryU m t * (X i : ℝ) := by
      funext i
      change ((ordinaryQU m x * X i : ℚ) : ℝ) = _
      rw [Rat.cast_mul, ordinary_cast_U]
    simp only [heq]
    exact ordinary_lambda_product h (fun i => (X i : ℝ))
  have hbox (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), ∀ α i,
      -A - δ ≤ L θ α i ∧ L θ α i ≤ log (lam * ordinaryU m t) + δ := by
    have hb := d.eventually_log_hazard_box_paper hl (Ao := A) rfl hδ
    filter_upwards [hb] with θ hθ
    intro α i
    exact ⟨(hθ α i).1, by simpa only [show (d.v i : ℝ) / (d.x i : ℝ) = ordinaryU m t from hratio i] using (hθ α i).2⟩
  have hcenter : Tendsto (fun θ => ∑ i, hazardExpectation (p θ) (fun α => L θ α i))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := d.law_tendsto_log_hazard_center hl hvol
  let f := meanOrderIndex (w := X) r K v lat.D lat.u
  let W := fun e : MeanExp X => (jetWeight X e.exponent : ℝ)
  have hmoment : Tendsto (fun θ => θ * cutoffThermal f W lat.D θ -
      lam * ((m : ℝ) + m * hazardResidualMean (p θ) (L θ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply (d.law_tendsto_residual_error_of_volume hm hl hvol).congr'
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    rw [d.law_expect_W_eq_cutoffThermal (show 0 < θ from hθ)]
    rfl
  exact ordinary_initial_of_hazard_moment h lat hv hX hκ bo b ho p L hp hbox hcenter hmoment
    (fun T => by
      let : Fintype (JetRows K (Fin.cases κ v) T) :=
        meanJetRowsFintype _ (Fin.cases hκ hv) T
      exact trial bo hv hκ (b T))

#print axioms ordinary_initial_mean_of_trial_cost

end PiClose
