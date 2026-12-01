import PinProofs

/-- The exact sine-limit statement on the site pin from the sole remaining
geometric condition: homogeneous representatives in the polynomial quotient. -/
theorem MO83550Pin.limit_of_homogeneous_quotients
    (geometry : OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * |Real.sin n|) Filter.atTop Filter.atTop := by
  refine OMA.R_mo_83550_R1.main ?_ MO83550Pin.Chord.OMA.solution
  refine OMA.R_mo_83550_R1_H1_R1.main ?_ MO83550Pin.Finite.OMA.solution
  refine OMA.R_mo_83550_R1_H1_R1_H1_R1.main MO83550Pin.Parameters.OMA.solution
    MO83550Pin.Selection.OMA.solution ?_ MO83550Pin.RankLoss.OMA.solution
  refine OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1.main ?_ MO83550Pin.Matrix.OMA.solution
  refine OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1.main ?_ MO83550Pin.Degree.OMA.solution
  exact OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.main geometry
    MO83550Pin.Interpolation.OMA.solution MO83550Pin.Congruence.OMA.solution

example (geometry : OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1) :
    type_of% @OMA.S_mo_83550.main :=
  MO83550Pin.limit_of_homogeneous_quotients geometry

#print axioms MO83550Pin.limit_of_homogeneous_quotients
