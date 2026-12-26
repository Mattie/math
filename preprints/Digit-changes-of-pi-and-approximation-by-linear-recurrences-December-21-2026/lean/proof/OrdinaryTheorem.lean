import OrdinaryGibbs
import TrialFinite
import JetsProp15

namespace PiClose
open scoped Topology

/-- All of §9 from the initial mean sequence in Proposition 17. -/
theorem ordinary_rational_count_of_initial (initial : OrdinaryInitialMeanProvider)
    {C : ℝ} (hC : 4 < C) :
    ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, (OrdinarySet ε).Finite ∧
      ((OrdinarySet ε).ncard : ℝ) ≤ C * ordinaryScale ε :=
  ordinary_rational_count_of_product_and_initial ordinaryProductInterpolation
    fullProductInterpolation initial hC

theorem ordinary_initial_mean : OrdinaryInitialMeanProvider :=
  ordinary_initial_mean_of_trial_cost (by
    intro m K r v X κ H bo hv hκ inst b
    exact meanTrial_cost bo hv hκ b)

/-- Paper 1 revision 7, Theorem 18, for distinct reduced rational values. -/
theorem ordinary_rational_count {C : ℝ} (hC : 4 < C) :
    ∀ᶠ ε : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, (OrdinarySet ε).Finite ∧
      ((OrdinarySet ε).ncard : ℝ) ≤ C * ordinaryScale ε :=
  ordinary_rational_count_of_initial ordinary_initial_mean hC

#print axioms ordinary_initial_mean
#print axioms ordinary_rational_count

end PiClose
