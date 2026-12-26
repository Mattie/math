import MeanPowerCount

namespace PiClose

noncomputable section

open scoped BigOperators Topology
open Filter

variable {n K : ℕ} {v w : Fin n → ℚ}
  {J : Fin K → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ}

def meanRowCount (K : ℕ) (v : Fin n → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) : ℕ :=
  @Fintype.card _ (meanJetRowsFintype (K := K) v hv H)

def meanRowConstant (K : ℕ) (v : Fin n → ℚ) : ℝ :=
  (K : ℝ) * (1 / (n.factorial * ∏ i, (v i : ℝ)))

theorem meanRowCount_eq (K : ℕ) (v : Fin n → ℚ) (hv : ∀ i, 0 < v i) (H : ℚ) :
    meanRowCount K v hv H =
      K * (OAI.PiExponent.strictWeightedSimplex (fun i => (v i : ℝ)) (H : ℝ)).card := by
  let := meanJetRowsFintype (K := K) v hv H
  have he := Fintype.card_congr
    ((Equiv.refl (Fin K)).prodCongr (meanRationalJetIndexEquiv v hv H))
  unfold meanRowCount
  simpa using he

theorem meanRowConstant_pos (hK : 0 < K) (hv : ∀ i, 0 < v i) :
    0 < meanRowConstant K v := by
  unfold meanRowConstant
  have hp : (0 : ℝ) < ∏ i, (v i : ℝ) :=
    Finset.prod_pos (fun i _ => by exact_mod_cast hv i)
  positivity

theorem tendsto_meanRowCount {L : Type*} {l : Filter L} {H : L → ℚ}
    (hH : Tendsto (fun j => (H j : ℝ)) l atTop) (hv : ∀ i, 0 < v i) :
    Tendsto (fun j => (meanRowCount K v hv (H j) : ℝ) / (H j : ℝ)^n)
      l (𝓝 (meanRowConstant K v)) := by
  unfold meanRowConstant
  convert ((OAI.PiExponent.tendsto_card_strictWeightedSimplex_rational v hv).comp hH).const_mul
    (K : ℝ) using 1
  funext j
  simp [meanRowCount_eq, mul_div_assoc]

theorem meanRowConstant_lift {d : ℚ} (hd : 0 < d) (hv : ∀ i, 0 < v i) :
    meanRowConstant K (Fin.cases d v) =
      meanRowConstant K v / ((n + 1 : ℝ) * (d : ℝ)) := by
  have hp : (0 : ℝ) < ∏ i, (v i : ℝ) :=
    Finset.prod_pos (fun i _ => by exact_mod_cast hv i)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [meanRowConstant, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp


/-- The bound holds eventually with any positive slack along every divergent cutoff sequence. -/
theorem meanPower_eventually_le {L : Type*} {l : Filter L} {H : L → ℚ} {B c : ℚ}
    (b : ∀ T : ℚ, MeanCutoffBasis J v w T)
    (hw : ∀ j, 0 < w j) (hv : ∀ j, 0 < v j) (hc : 0 < c)
    (hK : 0 < K) (hH : Tendsto (fun j => (H j : ℝ)) l atTop)
    (i : Fin n) (h : ∀ T : ℚ, 0 ≤ T → ∀ q : JetRows K v T → ℂ, ∃ p,
      (∀ a ∈ p.support, jetWeight w a ≤ c * T + B) ∧ meanJetEval J p = q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, (w i : ℝ) * (∑ a ∈ (b (H j)).columns, a.exponent i : ℕ) /
      ((H j : ℝ) * (meanRowCount K v hv (H j) : ℝ)) ≤ (c : ℝ) / (n + 1 : ℝ) + ε := by
  let d := w i / c
  have hd : 0 < d := div_pos (hw i) hc
  let V : Fin (n + 1) → ℚ := Fin.cases d v
  have hV : ∀ j, 0 < V j := Fin.cases hd hv
  let C : ℚ := (B + 1) / c
  let Q (j : L) := H j + C
  have hQ : Tendsto (fun j => (Q j : ℝ)) l atTop := by
    simpa [Q] using tendsto_atTop_add_const_right l (C : ℝ) hH
  have hR : Tendsto (fun j => ((Q j : ℝ) / H j) ^ (n + 1)) l (𝓝 (1 : ℝ)) := by
    have hδ : Tendsto (fun j => (C : ℝ) / H j) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hH
    have ht : Tendsto (fun j => 1 + (C : ℝ) / H j) l (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.add hδ
    have hp := ht.pow (n + 1)
    rw [one_pow] at hp
    apply hp.congr'
    filter_upwards [hH.eventually_gt_atTop (0 : ℝ)] with j hj
    congr 1
    simp only [Q, Rat.cast_add, add_div, div_self hj.ne']
  have hconst : 0 < meanRowConstant K v := meanRowConstant_pos hK hv
  have hul := (tendsto_meanRowCount (K := K) hQ hV).mul hR
  have hdl := tendsto_meanRowCount (K := K) hH hv
  have hlim := (hul.div hdl hconst.ne').const_mul (w i : ℝ)
  have hconstant : (w i : ℝ) * (meanRowConstant K V * 1 / meanRowConstant K v) =
      (c : ℝ) / (n + 1 : ℝ) := by
    rw [mul_one, show V = Fin.cases d v from rfl, meanRowConstant_lift hd hv]
    have hwi : (0 : ℝ) < w i := by exact_mod_cast hw i
    have hci : (0 : ℝ) < c := by exact_mod_cast hc
    dsimp [d]
    push_cast
    field_simp
  rw [hconstant] at hlim
  have hlim' : Tendsto (fun j => (w i : ℝ) * (meanRowCount K V hV (Q j) : ℝ) /
      ((H j : ℝ) * (meanRowCount K v hv (H j) : ℝ))) l (𝓝 ((c : ℝ) / (n + 1 : ℝ))) := by
    apply hlim.congr'
    filter_upwards [hH.eventually_gt_atTop (0 : ℝ), hQ.eventually_gt_atTop (0 : ℝ)] with j hj hq
    dsimp
    rw [div_pow, pow_succ (H j : ℝ) n]
    field_simp
  
  filter_upwards [hlim'.eventually_lt_const (lt_add_of_pos_right _ hε),
    hH.eventually_gt_atTop (0 : ℝ)] with j hj hp
  apply le_trans _ hj.le
  apply div_le_div_of_nonneg_right _ (mul_nonneg hp.le (Nat.cast_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (hw i).le)
  exact_mod_cast (meanPowerSum_le_augmentedRows (H := H j) b hw hv hc i h)

end

end PiClose

