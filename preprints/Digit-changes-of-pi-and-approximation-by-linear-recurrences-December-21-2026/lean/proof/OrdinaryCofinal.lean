import OrdinaryInterpolation
import JoinedTransport

namespace PiClose
open Real Filter OAI.PiExponent
open scoped Topology BigOperators

theorem ordinary_cofinal_of_mean_sequence {ι : Type*} {l : Filter ι} [l.NeBot]
    {m : ℕ} {x : ℝ} (h : OrdinaryRegular (m : ℝ) (ordinaryT m x))
    (a : Fin m → ℚ) (hheight : ∀ i, (m : ℝ)^2 ≤ log (a i).den)
    (H : ι → ℚ) (hH : Tendsto (fun j => (H j : ℝ)) l atTop) :
    let t := ordinaryT (m : ℝ) x
    let K := ordinaryK m t
    let r := fun i => approximatePeriod (a i).num (a i).den
    let w := fun i => ordinaryQHeight (a i)
    let v := fun i => ordinaryQU m x * w i
    let κ := ordinaryQKappa m x
    let c := ordinaryAllowance m t K
    let J := meanFullJet (K := K) r
    ∀ b : ∀ T : ℚ, MeanCutoffBasis J (Fin.cons κ v) (Fin.cons (K : ℚ) w) T,
    MeanInterpolation J (Fin.cons κ v) (Fin.cons (K : ℚ) w) c →
    ∀ E : ℝ, 0 ≤ E →
      E ≤ exp 1 * (3 * log ((m : ℝ) + 1) / m) *
        max (3 * log ((m : ℝ) + 1) / m) |log (ordinaryLambdaO m t * ordinaryU m t)| →
      (∀ η : ℝ, 0 < η → ∀ᶠ j in l, meanDegree (b (H j)) ≤ ordinaryMeanLimit m t E + η) →
      OrdinaryRationalCofinal t a := by
  classical
  dsimp only
  intro b hInterp E hE hBound hMean
  let t := ordinaryT (m : ℝ) x
  let K := ordinaryK m t
  let r := fun i => approximatePeriod (a i).num (a i).den
  let w := fun i => ordinaryQHeight (a i)
  let v := fun i => ordinaryQU m x * w i
  let κ := ordinaryQKappa m x
  let c := ordinaryAllowance m t K
  have hK := h.K_pos
  have hKQ : (0 : ℚ) < K := by exact_mod_cast hK
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hκR : (0 : ℝ) < κ := by
    rw [show (κ : ℝ) = ordinaryKappa m t from ordinary_cast_kappa m x]
    exact zero_lt_one.trans_le h.kappa_large
  have hκ : 0 < κ := by exact_mod_cast hκR
  have hU : 0 < ordinaryQU m x := by
    have hu : (0 : ℝ) < ordinaryQU m x := by
      rw [ordinary_cast_U]
      exact ordinary_U_pos h.m_pos.le
    exact_mod_cast hu
  have hw (i : Fin m) : 0 < w i := by
    have hh : (0 : ℝ) < w i := by
      rw [show (w i : ℝ) = (⌈log ((a i).den : ℝ)⌉₊ : ℝ) from ordinary_cast_height (a i)]
      exact (sq_pos_of_pos h.m_pos).trans_le ((hheight i).trans (Nat.le_ceil _))
    exact_mod_cast hh
  have hv (i : Fin m) : 0 < v i := mul_pos hU (hw i)
  have hvFull : ∀ i, 0 < (Fin.cons κ v : Fin (m + 1) → ℚ) i := by
    intro i
    cases i using Fin.cases
    · simpa only [Fin.cons_zero] using hκ
    · simpa only [Fin.cons_succ] using hv _
  have hwFull : ∀ i, 0 < (Fin.cons (K : ℚ) w : Fin (m + 1) → ℚ) i := by
    intro i
    cases i using Fin.cases
    · simpa only [Fin.cons_zero] using hKQ
    · simpa only [Fin.cons_succ] using hw _
  have hc_pos : 0 < c := ordinary_allowance_pos h hKR
  have hc_cap : c < 2 := ordinary_allowance_max h hKR le_rfl
  have hdet : ∀ᶠ j in l,
      let := meanJetRowsFintype (K := K) (Fin.cons κ v)
        (fun i => by cases i using Fin.cases <;> simp_all) (H j)
      (b (H j)).matrix.det ≠ 0 :=
    Filter.Eventually.of_forall fun j => by
      let := meanJetRowsFintype (K := K) (Fin.cons κ v) hvFull (H j)
      exact (b (H j)).det_ne_zero
  have hcap : ∀ᶠ j in l, ∀ a ∈ (b (H j)).columns,
      (jetWeight (Fin.cons (K : ℚ) w) a.exponent : ℝ) ≤ 2 * (H j : ℝ) := by
    obtain ⟨B, hB⟩ := hInterp.max_degree
    have hΔ : 0 < 2 - c := sub_pos.mpr hc_cap
    filter_upwards [hH.eventually (eventually_ge_atTop (max 0 (B / (2 - c))))] with j hj
    have hj₀ : (0 : ℝ) ≤ H j := (le_max_left _ _).trans hj
    have hB' : B ≤ (2 - c) * (H j : ℝ) := by
      have he := (div_le_iff₀ hΔ).mp ((le_max_right _ _).trans hj)
      linarith
    intro col hcol
    have h := hB _ (by exact_mod_cast hj₀) (b (H j)) col hcol
    linarith
  have hG (η : ℝ) (hη : 0 < η) : ∀ᶠ j in l, meanDegree (b (H j)) ≤
      1 + 30 * t * log ((m : ℝ) + 1) / m + η := by
    filter_upwards [hMean η hη] with j hj
    exact hj.trans (add_le_add (ordinary_mean_limit_bound h hE hBound) le_rfl)
  have hP (η : ℝ) (hη : 0 < η) : ∀ᶠ j in l, meanPower (b (H j)) 0 ≤
      2 / ((m : ℝ) + 2) + η := by
    filter_upwards [hInterp.power_bound (H := H) b hwFull hvFull hc_pos hK hH 0 hη] with j hj
    have hh : meanPower (b (H j)) 0 ≤ c / ((m : ℝ) + 2) + η := by
      simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using hj
    exact hh.trans (add_le_add (div_le_div_of_nonneg_right hc_cap.le (by positivity)) le_rfl)
  have hjoined := joined_cofinal_of_mean_sequence hκ hv H (fun j => b (H j)) hH hdet hcap hG hP
  have hweights : (fun i => (w i : ℝ)) = upperRoundedWeights (fun i => (a i).den) := by
    funext i
    exact ordinary_cast_height (a i)
  have hjet : (fun i => (v i : ℝ)) =
      (fun i => ordinaryU (m : ℝ) t * upperRoundedWeights (fun j => (a j).den) i) := by
    funext i
    change ((ordinaryQU m x * w i : ℚ) : ℝ) = _
    push_cast
    rw [ordinary_cast_U, congrFun hweights i]
  have hκcast : (κ : ℝ) = ordinaryKappa (m : ℝ) t := ordinary_cast_kappa m x
  rw [hκcast, hjet, hweights] at hjoined
  exact hjoined

end PiClose
