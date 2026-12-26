import OrdinaryProductParams
import MeanInterpolation

namespace PiClose
open Real Filter OAI.PiExponent
open scoped Topology BigOperators

private theorem ordinary_rational_slope_below {m : ℕ} {c u B C : ℝ}
    (hc : 0 < c) (hratio : 1 < c * u)
    (hB : B < c ^ m * u ^ m) (hC : C < c ^ (m + 1) * u ^ m) :
    ∃ d : ℚ, 0 < (d : ℝ) ∧ (d : ℝ) < c ∧
      1 < (d : ℝ) * u ∧ B < (d : ℝ)^m * u^m ∧ C < (d : ℝ)^(m+1) * u^m := by
  have hratioNear : ∀ᶠ z : ℝ in 𝓝 c, 1 < z * u :=
    (continuousAt_id.mul continuousAt_const).eventually (lt_mem_nhds hratio)
  have hBnear : ∀ᶠ z : ℝ in 𝓝 c, B < z ^ m * u ^ m :=
    ((continuousAt_id.pow m).mul continuousAt_const).eventually (lt_mem_nhds hB)
  have hCnear : ∀ᶠ z : ℝ in 𝓝 c, C < z ^ (m + 1) * u ^ m :=
    ((continuousAt_id.pow (m + 1)).mul continuousAt_const).eventually (lt_mem_nhds hC)
  have he : ∀ᶠ z : ℝ in 𝓝 c, 0 < z ∧ 1 < z * u ∧ B < z^m * u^m ∧ C < z^(m+1) * u^m :=
    (lt_mem_nhds hc).and (hratioNear.and (hBnear.and hCnear))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨d, hd₁, hd₂⟩ := exists_rat_btwn (show c - η < c by linarith)
  have hdist : dist (d : ℝ) c < η := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨hd, hr, hb, hC⟩ := hball hdist
  exact ⟨d, hd, hd₂, hr, hb, hC⟩

private theorem ordinary_interp_slope_mono {n K : ℕ} {v w : Fin n → ℚ}
    {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ} {c d : ℝ}
    (hc : MeanInterpolation J v w c) (hcd : c ≤ d) : MeanInterpolation J v w d := by
  obtain ⟨B, hB⟩ := hc
  refine ⟨B, fun H hH q => ?_⟩
  obtain ⟨p, hp, hq⟩ := hB H hH q
  refine ⟨p, fun a ha => (hp a ha).trans (add_le_add ?_ le_rfl), hq⟩
  exact mul_le_mul_of_nonneg_right hcd (by exact_mod_cast hH)

private theorem ordinary_productGap_of_le {m : ℕ} {x : ℝ} (hx : 1 < x)
    (h : OrdinaryRegular (m : ℝ) (ordinaryT m x)) (a : Fin m → ℚ)
    (ha : ∀ i, OrdinaryApprox (1 / x) (a i)) (hheight : ∀ i, (m : ℝ)^2 ≤ log (a i).den)
    (hinc : StrictMono (fun i => (a i).den))
    {d : ℚ} {w : ℝ} (hw : ordinaryKappa (m : ℝ) (ordinaryT m x) ≤ w)
    (hwK : w ≤ ordinaryK (m : ℝ) (ordinaryT m x))
    (hd : 0 < (d : ℝ)) (hc : (d : ℝ) ≤ ordinaryAllowance m (ordinaryT m x) w)
    (hratio : 1 < (d : ℝ) * ordinaryU m (ordinaryT m x))
    (hvolume : ((m : ℝ) + 1) * ordinaryK m (ordinaryT m x) <
      (d : ℝ)^m * ordinaryU m (ordinaryT m x)^m) :
    ProductGap m (ordinaryK m (ordinaryT m x)) (fun i => ordinaryQHeight (a i))
      (fun _ => ordinaryQU m x) d := by
  let t := ordinaryT (m : ℝ) x
  let u := ordinaryU (m : ℝ) t
  have hu : 0 < u := ordinary_U_pos h.m_pos.le
  have hheight_pos (i : Fin m) : 0 < (ordinaryQHeight (a i) : ℝ) := by
    rw [ordinary_cast_height]
    exact (sq_pos_of_pos h.m_pos).trans_le ((hheight i).trans (Nat.le_ceil _))
  have hprod : (∏ _i : Fin m, ordinaryQU m x : ℚ) = (ordinaryQU m x)^m := by simp
  refine ⟨by exact_mod_cast hd, fun i => by exact_mod_cast hheight_pos i, ?_, ?_, ?_⟩
  · intro i
    have hratio' : 1 < (d : ℝ) * (ordinaryQU m x : ℝ) := by rwa [ordinary_cast_U]
    exact_mod_cast hratio'
  · intro i j k _ hk
    have hjk : j < k := Fin.lt_def.mpr (by omega)
    have hg := ordinary_product_gap_real hx h a ha hheight hinc hw hwK j k hjk
    have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hu.le)
      (hheight_pos j).le).trans hg
    have hcast : (ordinaryQU m x : ℝ) = u := ordinary_cast_U m x
    rw [← hcast] at hh
    exact_mod_cast hh
  · rw [hprod]
    have hr : ((↑(m + 1) : ℝ)) * ordinaryK m (ordinaryT m x) <
        (d : ℝ)^m * (ordinaryQU m x : ℝ)^m := by
      rw [ordinary_cast_U]
      exact_mod_cast hvolume
    exact_mod_cast hr

theorem ordinary_jet_interpolation_of_product
    (jetsO : OrdinaryProductInterpolation) (jetsF : FullProductInterpolation)
    {m : ℕ} {x : ℝ} (hx : 1 < x)
    (h : OrdinaryRegular (m : ℝ) (ordinaryT m x)) (a : Fin m → ℚ)
    (ha : ∀ i, OrdinaryApprox (1 / x) (a i))
    (hheight : ∀ i, (m : ℝ)^2 ≤ log (a i).den) (hinc : StrictMono (fun i => (a i).den)) :
    let t := ordinaryT (m : ℝ) x
    let K := ordinaryK m t
    let r := fun i => approximatePeriod (a i).num (a i).den
    let xq := fun i => ordinaryQHeight (a i)
    let vq := fun i => ordinaryQU m x * xq i
    let κ := ordinaryQKappa m x
    MeanInterpolation (meanOrdinaryJet (K := K) r) vq xq (ordinaryAllowanceO m t) ∧
    ∀ w : ℚ, κ ≤ w → w ≤ K →
      MeanInterpolation (meanFullJet (K := K) r) (Fin.cons κ vq) (Fin.cons w xq)
        (ordinaryAllowance m t w) := by
  dsimp only
  let t := ordinaryT (m : ℝ) x
  let K := ordinaryK m t
  let r := fun i => approximatePeriod (a i).num (a i).den
  let X := fun i => ordinaryQHeight (a i)
  let u := ordinaryU (m : ℝ) t
  let vq := fun i => ordinaryQU m x * X i
  let κ := ordinaryKappa (m : ℝ) t
  let κq := ordinaryQKappa m x
  have hm : 0 < m := by exact_mod_cast h.m_pos
  have hK := h.K_pos
  have hu : 0 < u := ordinary_U_pos h.m_pos.le
  have hκ : 0 < κ := zero_lt_one.trans_le h.kappa_large
  have hκq : 0 < κq := by
    have he : (0 : ℝ) < κq := by rwa [ordinary_cast_kappa]
    exact_mod_cast he
  have hcent := ordinary_positive_center a ha
  constructor
  · let c := ordinaryAllowanceO m t
    have hc : 0 < c := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hvol := (ordinary_product_volume_real h (w := κ) le_rfl).1
    obtain ⟨d, hd, hdc, hdu, hvol', _⟩ := ordinary_rational_slope_below hc
      (ordinary_allowanceO_ratio h) hvol (show 0 < c ^ (m+1) * u^m by positivity)
    have hfull : c ≤ ordinaryAllowance m t κ := ordinary_allowanceO_le_full h le_rfl
    have hg := ordinary_productGap_of_le hx h a ha hheight hinc
      (w := κ) le_rfl h.kappa_lt_K.le hd (hdc.le.trans hfull) hdu hvol'
    have hi := jetsO (m := m) (K := K) hm hK r hcent X (fun _ => ordinaryQU m x) d hg
    exact ordinary_interp_slope_mono (MeanInterpolation.of_weighted hi) hdc.le
  · intro w hw hwK
    let c := ordinaryAllowance m t w
    have hκcast : (κq : ℝ) = κ := ordinary_cast_kappa m x
    have hw₁ : κ ≤ (w : ℝ) := by
      rw [← hκcast]
      exact_mod_cast hw
    have hwK₁ : (w : ℝ) ≤ K := by exact_mod_cast hwK
    have hwp : 0 < (w : ℝ) := hκ.trans_le hw₁
    have hc : 0 < c := ordinary_allowance_pos h hwp
    have hratio : 1 < c * u := (ordinary_allowanceO_ratio h).trans_le
      (mul_le_mul_of_nonneg_right (ordinary_allowanceO_le_full h hw₁) hu.le)
    obtain ⟨_, hB, hC⟩ := ordinary_product_volume_real h hw₁
    obtain ⟨d, hd, hdc, hdu, hB', hC'⟩ := ordinary_rational_slope_below hc hratio hB hC
    have hg := ordinary_productGap_of_le hx h a ha hheight hinc hw₁ hwK₁ hd hdc.le hdu hB'
    have hwp' : 0 < w := by exact_mod_cast hwp
    have hvol : ProductFullVolume m K X (fun _ => ordinaryQU m x) w κq d := by
      refine ⟨hwp', hκq, ?_, ?_⟩
      · intro i _
        have hp : (d : ℝ) * κ ≤ (X i : ℝ) := by
          calc
            _ ≤ c * κ := mul_le_mul_of_nonneg_right hdc.le hκ.le
            _ ≤ (m : ℝ)^2 := ordinary_clears_first h hwp hwK₁
            _ ≤ _ := by rw [ordinary_cast_height]; exact (hheight i).trans (Nat.le_ceil _)
        rw [← hκcast] at hp
        exact_mod_cast hp
      · have hC'' : (↑(m + 1) : ℝ)^2 * K * ((w : ℝ) / (κq : ℝ)) <
            (d : ℝ)^(m+1) * (ordinaryQU m x : ℝ)^m := by
          rw [hκcast, ordinary_cast_U]
          push_cast
          exact hC'
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (show ((↑(m + 1) : ℚ)^2 * K * (w / κq)) < d^(m+1) * (ordinaryQU m x)^m by exact_mod_cast hC'')
    have hi := jetsF (m := m) (K := K) hm hK r hcent X (fun _ => ordinaryQU m x) w κq d hg hvol
    exact ordinary_interp_slope_mono (MeanInterpolation.of_weighted hi) hdc.le

end PiClose
