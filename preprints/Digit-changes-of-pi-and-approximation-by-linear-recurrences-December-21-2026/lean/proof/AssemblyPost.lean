import AssemblyBudget
import AssemblyPNTRate

/-! Cancellation of all first order costs in the two determinant estimates. -/
namespace PiClose
open Real Filter Finset
open scoped Topology
noncomputable section

namespace Run
variable {a d D : ℝ} (r : Run a d D)

def Post (η : ℝ) : Prop :=
  r.A + r.share * r.B ≤
    r.G η + r.Nbar - (1-r.share) * r.Wbar + r.L η * (r.G η-r.Wbar) +
    r.share * r.B^2/(r.M+2) + r.A^2/(r.M+2) +
    r.P/r.M + log 2/(r.k*(r.M+2)) + r.maxDegree

theorem post_reduce {η : ℝ} (hp : r.Post η) (hm : 0 < r.m) :
    r.A + r.B ≤ r.G η + r.Nbar + r.L η * (r.G η-r.Wbar) +
      (r.A^2+r.B^2)/(r.M+2) + r.P/r.M + log 2/(r.k*(r.M+2)) +
      r.maxDegree + r.δ*r.B := by
  have hM := r.M_pos hm
  have hδ : 0 ≤ r.δ := by unfold δ; positivity
  have hw := mul_nonneg hδ r.Wbar_nonneg
  have hb : r.share * r.B^2/(r.M+2) ≤ r.B^2/(r.M+2) := by
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ hδ))
      (by positivity)
  unfold Post at hp
  unfold share at hp hb
  rw [add_div]
  linarith only [hp,hw,hb]

theorem budget_bound {η : ℝ} (hp : r.Post η) (hm : 0 < r.m)
    (hk : 0 < r.k) (hη : 0 < η) (he : η ≤ 1) :
    r.M * (r.A + r.B - (1+r.N)) ≤ r.budget η := by
  have hM := r.M_pos hm
  have h1 : r.M*(r.G η-1) = η-1 := by unfold G;field_simp;ring
  have h2 : r.M*(r.Nbar-r.N) = -2*r.N*(r.M/(r.M+2)) := by unfold Nbar; field_simp;ring
  have h3 : r.M*(r.δ*r.B) = r.B/r.M := by unfold δ;field_simp
  have h4 : r.M*r.maxDegree = 2*(log (8*r.K*r.R)/r.M+r.maxU/r.M) := by
    unfold maxDegree;field_simp
  have h5 : r.M*(r.P/r.M) = 2/r.M := mul_div_cancel₀ _ hM.ne'
  have h6 : r.M*(log 2/(r.k*(r.M+2))) = log 2/r.k*(r.M/(r.M+2)) := by field_simp
  have h9 : r.M*((r.A^2+r.B^2)/(r.M+2)) = (r.A^2+r.B^2)*(r.M/(r.M+2)) := by ring
  have h7 := r.clearing_cost hm hk hη he
  have h8 := mul_le_mul_of_nonneg_left (r.post_reduce hp hm) hM.le
  unfold L at h8
  unfold budget
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9]

end Run

def PostComparison : Prop :=
  ∀ a d D : ℝ, 0 < a → a < 1/2 → 0 < d → d < D →
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ r in Run.large a d D, r.Post η

theorem exponential_of_post (h : PostComparison) : ExponentialComparison := by
  intro a d D ha ha' hd hD
  obtain ⟨L,hL,hb⟩ := Run.shifts_bounded (D:=D) ha ha' hd
  refine ⟨L,hL,?_⟩
  intro ε he
  let η := min 1 (ε/3)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη' : 2*η < ε := by dsimp [η]; linarith [min_le_right (1:ℝ) (ε/3)]
  have hh := h a d D ha ha' hd hD η hη (min_le_left _ _)
  have all : ∀ᶠ r in Run.large a d D, (|r.aShift| ≤ L ∧ |r.bShift| ≤ L ∧
      ∀ i, |r.shift i| ≤ L) ∧ log (1-2*a) - ε ≤ log r.cRatio ∧
      r.A + r.B ≤ 1 + r.N + ε/r.M ∧ 0 < r.m := by
    filter_upwards [hh,hb,(Run.log_ratio_lim ha ha' hd).eventually_const_lt
      (show log (1-2*a) - ε < log (1-2*a) by linarith),
      (Run.budget_lim η ha ha' hd).eventually_lt_const hη',
      (Run.k_top hd).eventually (eventually_gt_atTop 0), Run.m_pos]
      with r hpost hbd hr hg hk hm
    refine ⟨hbd,hr.le,?_,hm⟩
    have hbudget := (r.budget_bound hpost hm hk hη (min_le_left _ _)).trans hg.le
    rw [mul_comm] at hbudget
    exact sub_le_iff_le_add'.mp ((le_div_iff₀ (r.M_pos hm)).mpr hbudget)
  filter_upwards [eventually_comap.mp all] with m h x
  let r : Run a d D := ⟨m,x,(MixedWeights.exists_weights x).some⟩
  obtain ⟨⟨h1,h2,h3⟩,h4,h5,hm⟩ := h r rfl
  refine ⟨r.aShift,r.bShift,r.shift,h1,h2,h3,?_,?_⟩
  · rw [← r.shift_eq] at h4
    exact h4
  rw [r.A_eq hm,r.B_eq hm,r.N_eq hm] at h5
  exact h5

theorem mixed_of_post (h : PostComparison) : MixedComparison :=
  mixed_of_exponential (exponential_of_post h)

#print axioms mixed_of_post
end
end PiClose
