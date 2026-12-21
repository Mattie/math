module

public import WindowScale
public import PairedEstimate

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Thin FibonacciSpacing
open scoped goldenRatio Topology
namespace FibFrame.Gates

def within (n : ℕ) : ℕ := ∏ i, indexNormResultant (indexCells n) i
def cross (n : ℕ) (e : Charges n) : ℕ := ∏ i, e i
def minors (n : ℕ) (u v : ℤ) (p : Selection n (jetLength n)) :=
  minorValue n (jetLength n) u v p

theorem credit_eq (n : ℕ) (e : Charges n) : gateCredit n e = cross n e * within n :=
  Finset.prod_mul_distrib

theorem pair_pos {z : GoldenField} (hz : z ≠ 0) : 0 < pairSize z :=
  mul_pos (abs_pos.mpr ((map_ne_zero_iff _ goldenEmbPlus.injective).mpr hz))
    (abs_pos.mpr ((map_ne_zero_iff _ goldenEmbMinus.injective).mpr hz))

theorem clear_cost {D : ℕ} (hD : 0 < D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ J R : ℕ, J ≤ n → R ≤ n →
      score n ((D:ℝ)^(J*(2*R))) ≤ ε := by
  have ht : Tendsto (fun n : ℕ => baseLog D / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds he),eventually_gt_atTop (0:ℕ)] with n hn hn0 J R hJ hR
  refine le_trans ?_ (show baseLog D / (n:ℝ) ≤ ε from le_of_lt hn)
  have hlog : 0 ≤ Real.log (D:ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hmul : ((J*(2*R):ℕ):ℝ) ≤ ((n*(2*n):ℕ):ℝ) :=
    by exact_mod_cast Nat.mul_le_mul hJ (Nat.mul_le_mul_left 2 hR)
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  rw [score,Real.log_pow]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmul hlog) (score_pos hn0).le).trans_eq ?_
  unfold baseLog
  push_cast
  field_simp [logφ_pos.ne']

theorem arithmetic_score (hex : Exceptional sumFib (Numeric.ν:ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, equations n (jetLength n) ≤ n →
      ∀ u v : ℤ, v ≠ 0 → ∀ e : Charges n, legal e →
      ∃ p : Selection n (jetLength n), minors n u v p ≠ 0 ∧ 0 < within n ∧
        score n (within n) + score n (cross n e) + (Numeric.M:ℝ)*(Numeric.massIncl:ℝ) ≤
          score n (pairSize (minors n u v p)) + 2*ε := by
  obtain ⟨D,hD,hp⟩ := paired_estimate large_exp hex
  filter_upwards [eventually_gt_atTop (0:ℕ),hp,clear_cost hD he,testCredit_lower he] with
    n hn hh hd hs hR u v hv e he'
  obtain ⟨p,hp,hg,ha⟩ := hh (jetLength n) u v hv e he'
  rw [credit_eq] at hg ha
  rw [Nat.cast_mul] at ha
  have hc := Nat.pos_of_mul_pos_right hg
  have hw := Nat.pos_of_mul_pos_left hg
  have h₁ : (0:ℝ) < within n := by exact_mod_cast hw
  have h₂ : (0:ℝ) < cross n e := by exact_mod_cast hc
  have h₃ : (0:ℝ) < testCredit n := by exact_mod_cast testCredit_pos n
  have hlog := score_le hn (mul_pos (mul_pos h₂ h₁) h₃) ha
  rw [score_mul n (mul_pos h₂ h₁) h₃,score_mul n h₂ h₁,score_mul n
    (pow_pos (by exact_mod_cast hD) _) (pair_pos hp)] at hlog
  change _ ≤ score n (testCredit n) at hs
  refine ⟨p,hp,hw,?_⟩
  unfold minors
  linarith only [hs,hlog,hd _ _ (jetLength_le n) hR]

end FibFrame.Gates
