import JetQuotient
import PinnedH1Inputs
import OAI.NumberTheory.PiExponent.Jets.AdmissibleJetSurjectivity

namespace MO83550.PinnedEndpoint
open OAI OAI.PiExponent AdmissibleBlowupGeometry

theorem fixedChart_of_geometry
    (d : AdmissibleParameters (5/2) Arithmetic.lcmConstant (Real.log 2 / 4)) : FixedChart d := by
  refine ⟨Index d, exponents d, (scale d).radius, logCutoff d, (scale d).jetPowers,
    Nat.cast_pos.mpr (scale d).radius_pos, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [Rat.cast_natCast] using WeightedHomogeneousSubstitution.admissible_exponent_budget d i
  · intro i
    rw [mul_comm, (scale d).jetPowers_eq]
  · exact fun i => (logCutoff_strict d i).le
  · filter_upwards [MO83550Jet.eventual_homogeneous_quotient d
        (AdmissibleJetSurjectivity.eventually_jetRestriction_surjective d)] with n hn
    rw [MO83550Jet.polynomialIdeal_explicit] at hn
    exact hn

theorem h1 : OMA.R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 :=
  h1_of_fixed_chart fixedChart_of_geometry

end MO83550.PinnedEndpoint

#print axioms MO83550.PinnedEndpoint.h1
