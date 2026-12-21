module

public import StarPriceBridge
public import StarAlignGerm

@[expose] public section

namespace FibFrame.Gates
open Packed

theorem star_bounds : StarColumnBound ∧ StarAlignment :=
  star_bounds_of_analytic starSlope_at_x starA_orbit_ne star_jet_orbit

theorem verified_star_positive : StarPositiveGoal :=
  star_positive_goal_of_bound star_bounds.1

theorem verified_star_positiveJ : StarPositiveGoalJ :=
  star_positive_goalJ_of_alignment star_bounds.1 star_bounds.2


end FibFrame.Gates
