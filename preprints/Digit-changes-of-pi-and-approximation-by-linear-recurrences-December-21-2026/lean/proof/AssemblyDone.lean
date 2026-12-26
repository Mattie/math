import AssemblyExact
import LowerPaper
import AssemblyDigits

/-! Reduction of Theorem 1 to the simultaneous minor assertion in Proposition 17.
All arithmetic, analytic and asymptotic comparisons are included. -/
namespace PiClose
open PiExchange Real Filter Finset
noncomputable section

namespace Run
variable {a d D : ℝ} (r : Run a d D)

theorem share_lower (hm : 0 < r.m) : 0 ≤ r.share := by
  have h : 1 ≤ r.M := by unfold M;exact_mod_cast hm
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_pow₀ (n:=2) h) |>.trans (by norm_num))

theorem smooth_share (hm : 0 < r.m) (i : Fin r.m) :
    r.share * log (r.x.q i) ≤ (r.x.n i:ℝ)*log r.x.b := by
  have hb := r.x.hb
  apply lower_share_of_log_cofactor _ _ _ _ (r.x.pos i) (by omega) (r.x.smooth i)
  have h := r.M_pos hm
  rw [δ,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact r.x.cof i

theorem analytic_cost (ha : 0 < a) (hm : 0 < r.m) (hs : 0 < r.S) (hc : 0 < r.C) :
    joinedAnalyticCost r.W.K r.k r.w r.v r.X r.ν r.R 2 r.A (r.M^2) r.maxU =
      r.maxDegree + r.A^2/(r.M+2) + log 2/(r.k*(r.M+2)) := by
  have hν : 0 < ∏ i, r.ν i := prod_pos fun _ _ => exp_pos _
  unfold joinedAnalyticCost
  rw [r.volume ha hs,pow_add,← mul_assoc r.w, r.A_power ha hm hs hc]
  have he : 2 * radiusCollisionCost r.R r.W.K = r.C := by
    unfold radiusCollisionCost;exact mul_div_cancel₀ _ (by norm_num)
  rw [he]
  congr 2
  change r.C * (∏ i, r.ν i) * r.A^2 / (r.C * 1 * (r.M+2) * ∏ i, r.ν i) = _
  field_simp

theorem post_of_minors {η : ℝ} (ha : 0 < a) (hm : 0 < r.m) (hs : 0 < r.S)
    (hc : 0 < r.C) (hR : 32*r.K ≤ r.R) (hη : 0 < η)
    (hcl : ∀ i, log (Nat.lcmUpto (r.cut i)) ≤ r.L η * r.X i)
    (hminors : r.Minors η) : r.Post η := by
  have hK := r.K_pos ha
  have hk := r.k_pos hs
  have hw := r.w_pos ha hs
  have hM := r.M_pos hm
  have hR' : 16*r.K < r.R := by linarith
  have hu : 0 < r.maxU := exp_pos _
  have hb := r.x.hb
  let Y : NNReal := ⟨r.R,(r.R_pos ha hs hm).le⟩
  have hy : (Y:ℝ) = r.R := rfl
  have hex := joined_same_base (A := r.A) (B := r.B) (xmin := r.M^2)
    (νmax := r.maxU) (U := r.share) (L := r.L η)
    r.x.p r.x.q r.x.f r.x.n r.x.b r.ν r.v Y
    (r.W.K_pos ha.le) hk r.v_pos hw (by norm_num : (0:ℝ)<2)
    (exp_pos _) (exp_pos _) hR' (by positivity)
    (by rw [r.X_eq];exact r.X_le)
    (fun i => le_trans (by decide) (r.x.den i)) (fun _ => exp_pos _) hu.le r.ν_le
    r.x.approx (by omega) r.x.smooth (r.share_lower hm)
    (sub_le_self _ (by unfold δ; positivity))
    (r.smooth_share hm) (by unfold L;positivity) (by rw [r.X_eq];exact hcl) hminors
  dsimp only at hex
  rw [hy,r.X_eq,r.W_limit hm,r.N_limit hm,r.volume ha hs,r.analytic_cost ha hm hs hc] at hex
  have he : (r.W.K:ℝ) * r.B^(r.m+2) = r.B^2 := by
    change r.K * r.B^(r.m+2) = _
    rw [pow_add, ← mul_assoc, r.B_power ha hm,one_mul]
  have he' : (r.R/r.w) * r.P = r.P/r.M := by unfold R;field_simp
  rw [he,one_mul,he',← mul_div_assoc r.share] at hex
  unfold Post
  change r.A + r.share * r.B ≤ _ at hex
  change r.A + r.share * r.B ≤ _
  simp only [M] at hex ⊢
  linarith only [hex]
end Run

def MixedMinors : Prop :=
  ∀ a d D : ℝ, 0 < a → a < 1/2 → 0 < d → d < D →
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ r in Run.large a d D, r.Minors η

theorem post_of_mixed_minors (h : MixedMinors) : PostComparison := by
  intro a d D ha ha' hd hD η hη he
  filter_upwards [h a d D ha ha' hd hD η hη he, Run.m_pos,
    (Run.S_top hd).eventually (eventually_gt_atTop 0),
    (Run.C_top ha ha' hd).eventually (eventually_gt_atTop 0),
    Run.radius_large ha ha' hd, Run.clearing hd hη] with r hr hm hs hc hR hl
  exact r.post_of_minors ha hm hs hc hR hη hl hr

theorem digits_of_mixed_minors (h : MixedMinors) :
    ∀ᶠ N : ℕ in atTop,
      (∀ b : ℕ, 2 ≤ b → (log N)^2 / 10 < (changes b N:ℝ)) ∧
      ∀ d : ℕ, d < 2 → (log N)^2 / 10 <
        (((range N).filter fun i => digit 2 i = d).card:ℝ) :=
  digits_of_mixed (mixed_of_post (post_of_mixed_minors h))

#print axioms digits_of_mixed_minors
#check digits_of_mixed_minors
end
end PiClose
