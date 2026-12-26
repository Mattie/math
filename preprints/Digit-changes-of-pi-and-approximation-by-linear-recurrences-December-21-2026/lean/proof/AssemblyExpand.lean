import AssemblyTaylor

/-! Cancellation of the constant and linear terms in the mixed comparison.
This module separates uniform errors from the fixed-cutoff limits. -/
namespace PiClose
open PiMixedExponents Real Filter Finset
noncomputable section

variable {m : ℕ} {a d D : ℝ}

theorem mean_bounds {x : Fin m → ℝ} (hm : 0 < m) {L U : ℝ}
    (h : ∀ i, L ≤ x i ∧ x i ≤ U) : L ≤ mean x ∧ mean x ≤ U := by
  have hp : (0:ℝ) < m := by positivity
  unfold mean
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · simpa [mul_comm] using (sum_le_sum (s := univ) (fun i _ => (h i).1))
  · simpa [mul_comm] using (sum_le_sum (s := univ) (fun i _ => (h i).2))

theorem mean_taylor_upper {l s b : Fin m → ℝ} {η : ℝ} (hm : 0 < m)
    (h : ∀ i, (m:ℝ) * (exp ((l i-s i)/√m + b i/m) - 1 - (l i-s i)/√m) -
      (b i + (l i-s i)^2 / 2) ≤ η) :
    (m:ℝ) * (mean (fun i => exp ((l i-s i)/√m + b i/m)) - 1 -
      (mean l - mean s)/√m) - (mean b + mean (fun i => (l i-s i)^2)/2) ≤ η := by
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div, sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hp : (0:ℝ) < m := by positivity
  unfold mean
  apply le_of_mul_le_mul_left _ hp
  convert hh using 1
  field_simp

/-- The input still permits the auxiliary uᵢ to be rational and the base count K
to be rounded down. All three logarithmic shifts are measured on the scale 1/m. -/
def ExponentialComparison : Prop :=
  ∀ a d D : ℝ, 0 < a → a < 1/2 → 0 < d → d < D →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ η : ℝ, 0 < η →
    ∀ᶠ m : ℕ in atTop, ∀ x : MixedTuple m a d D,
      ∃ A B : ℝ, ∃ b : Fin m → ℝ, |A| ≤ L ∧ |B| ≤ L ∧ (∀ i, |b i| ≤ L) ∧
      log (1-2*a) - η ≤ A + B - mean b ∧
      exp ((mean x.l - (1-a)*mean x.s)/√m + A/m) +
        exp ((-(a*mean x.s))/√m + B/m) ≤
      1 + mean (fun i => exp ((x.l i - x.s i)/√m + b i/m)) + η/m

theorem mixed_of_exponential (h : ExponentialComparison) : MixedComparison := by
  intro a d D ε ha ha' hd hD he
  obtain ⟨L,hL,hE⟩ := h a d D ha ha' hd hD
  let η := ε/5
  have hη : 0 < η := by unfold η; positivity
  have hp := hd.trans hD
  filter_upwards [hE η hη, eventually_gt_atTop (0:ℕ),
    exp_taylor_uniform (show 0 ≤ D + L by positivity) hη] with m ht hm t x
  obtain ⟨A,B,b,hA,hB,hb,hl,hu⟩ := ht x
  obtain ⟨h1,h2⟩ := mean_bounds hm (fun i => And.intro (x.bounded i).1 (x.bounded i).2.1)
  obtain ⟨h3,h4⟩ := mean_bounds hm (fun i => (x.bounded i).2.2)
  have ha1 : |mean x.l - (1-a)*mean x.s| ≤ D + L := by
    rw [abs_le]; constructor <;> nlinarith
  have ha2 : |-(a*mean x.s)| ≤ D + L := by
    rw [abs_le]; constructor <;> nlinarith
  have hdif (i : Fin m) : |x.l i - x.s i| ≤ D + L := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := x.bounded i
    rw [abs_le]; constructor <;> linarith
  have et := (abs_le.mp (t _ _ ha1 (hA.trans (le_add_of_nonneg_left hp.le)))).1
  have eu := (abs_le.mp (t _ _ ha2 (hB.trans (le_add_of_nonneg_left hp.le)))).1
  have ev := mean_taylor_upper (l := x.l) (s := x.s) (b := b) (η := η) hm (fun i =>
    (abs_le.mp (t _ _ (hdif i) ((hb i).trans (le_add_of_nonneg_left hp.le)))).2)
  have hm' : (0:ℝ) < m := by positivity
  have hw := mul_le_mul_of_nonneg_left hu hm'.le
  rw [mul_add, mul_add, mul_div_cancel₀ _ hm'.ne'] at hw
  unfold prefixMixed
  rw [← mixed_quadratic hm.ne']
  have eq : 5 * η = ε := by unfold η; ring
  have lin : (mean x.l - mean x.s)/√m =
      (mean x.l - (1-a)*mean x.s)/√m + (-(a*mean x.s))/√m := by ring
  rw [lin] at ev
  linarith only [et,eu,ev,hl,hw,eq]

#print axioms mixed_of_exponential
end
end PiClose
