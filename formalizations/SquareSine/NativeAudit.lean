import SquareSine

-- Elaborate the published statement separately from the proof declaration.
example :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * |Real.sin n|) Filter.atTop Filter.atTop :=
  SquareSine.limit

-- Import the catalogue proposition only. Its placeholder proof is unused.
example : type_of% @OMA.S_mo_83550.main := SquareSine.limit

/-- info: 'SquareSine.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquareSine.limit

/-- info: 'MO83550.PinnedEndpoint.h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MO83550.PinnedEndpoint.h1
