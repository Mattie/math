import JetConditionalLimit
import PinnedH1

namespace SquareSine

/-- The square-sine sequence tends to positive infinity along the natural numbers. -/
theorem limit :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * |Real.sin n|) Filter.atTop Filter.atTop :=
  MO83550Pin.limit_of_homogeneous_quotients MO83550.PinnedEndpoint.h1

end SquareSine
