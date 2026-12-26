/- Adapted from Mick Darling, PiExchangeComplexity, ebcafabf (Apache-2.0).
Add the new endpoint and intermediate axiom reports. -/
import PiExchangeComplexity

#print axioms PiExchange.gaps
#print axioms PiExchange.ratioOfAdjacent
#print axioms PiExchange.chainOfAdjacent
#print axioms PiExchange.digit_lower
#print axioms PiExchange.other_digits
#print axioms PiExchange.nonzero_digits
#print axioms PiExchange.binary_digits
#print axioms PiExchange.Certificate.empty
#print axioms PiExchange.Certificate.annihilator
#print axioms PiExchange.theoremC
#print axioms PiExchange.piOrdinaryFinite
#print axioms PiExchange.piOrdinaryCount
#print axioms PiExchange.piMarkingBound
#print axioms PiExchange.theoremDFinite
#print axioms PiExchange.theoremD
#print axioms PiExchange.piOtherDigits
#print axioms PiExchange.piNonzeroDigits
#print axioms PiExchange.piBinaryDigits
#print axioms PiExchange.piTemplateFinite
#print axioms PiExchange.piTemplates
#print axioms PiExchange.piWeyl
#print axioms PiExchange.templateFinite
#print axioms PiExchange.templateSaving
#print axioms PiExchange.ordinaryFinite
#print axioms PiExchange.ordinaryLogBound
#print axioms PiExchange.admissible
#print axioms PiExchange.different_lower
#print axioms PiExchange.tailAt_bounds
#print axioms PiExchange.tailAt_step
#print axioms PiExchange.agreement
#print axioms PiExchange.exceptional_of_close
#print axioms PiExchange.mark_of_constant
#print axioms PiExchange.cells
#print axioms PiExchange.finiteChanges
#print axioms PiExchange.frameExchange
#print axioms PiExchange.ordinaryExchange
#print axioms PiExchange.ell_bound
#print axioms PiExchange.loss_bound
#print axioms PiExchange.margins
#print axioms PiExchange.reserves
#print axioms PiExchange.sigma_margins
#print axioms PiExchange.selectSpaced
#print axioms PiExchange.markingBound
#print axioms PiExchange.optimize
#print axioms PiExchange.ordinaryCount
#print axioms PiExchange.ordinaryPolynomial
#print axioms PiExchange.collisionGrowth
#print axioms PiExchange.jetDecay
#print axioms PiExchange.reciprocalMargin
#print axioms PiExchange.mult_eq
#print axioms PiExchange.ratioData
#print axioms PiExchange.weightBudget
#print axioms PiExchange.Hpos
#print axioms PiExchange.W_eq
#print axioms PiExchange.W64
#print axioms PiExchange.dim_pos
#print axioms PiExchange.dim_bounds
#print axioms PiExchange.t_bounds
#print axioms PiExchange.mult_pos
#print axioms PiExchange.D_large
#print axioms PiExchange.ell_spec
#print axioms PiExchange.scale_mass
#print axioms PiExchange.scale_decay
#print axioms PiExchange.scale_growth
#print axioms PiExchange.tupleExclusion
#print axioms PiExchange.weylSaving
#print axioms PiExchange.Ratio.oneM
#print axioms PiExchange.Ratio.oneR
#print axioms PiExchange.Ratio.pos
#print axioms PiExchange.Ratio.bound
#print axioms PiExchange.Ratio.gap
#print axioms PiExchange.Certificate.survive.eq_1
#print axioms PiExchange.Certificate.hit.eq_1
#print axioms PiExchange.Certificate.pairs.eq_1
#print axioms PiExchange.u.eq_1
#print axioms PiExchange.sig.eq_1
#print axioms PiExchange.t.eq_1
#print axioms PiExchange.H.eq_1
#print axioms PiExchange.W.eq_1
#print axioms PiExchange.wave.eq_1
#print axioms PiExchange.phase.eq_1
#print axioms OAI.PiExponent.interpolationSeparationConstant_pos
#print axioms OAI.PiExponent.weightErrorCoefficient_nonneg
#print axioms OAI.PiExponent.exists_initial_scale
#print axioms OAI.PiExponent.exists_admissible_parameters_of_base_of_pred
#print axioms OAI.PiExponent.exists_admissible_parameters_of_base
#print axioms OAI.PiExponent.exists_admissible_parameters
#print axioms OAI.PiExponent.AdmissibleParameters.cast_rationalWeight
#print axioms OAI.PiExponent.AdmissibleParameters.rationalWeight_pos
#print axioms OAI.PiExponent.AdmissibleParameters.multiplicity_constant_bound
#print axioms OAI.PiExponent.AdmissibleParameters.rectangular_multiplicity_constant_bound
#print axioms OAI.PiExponent.AdmissibleParameters.separated_weight_products
#print axioms OAI.PiExponent.AdmissibleParameters.total_error_lt_gap
#print axioms OAI.PiExponent.AdmissibleParameters.collision_exceeds_one_add_error
#print axioms OAI.PiExponent.AdmissibleParameters.error_sum_eq
#print axioms OAI.PiExponent.AdmissibleParameters.error_sum_lt_gap
#print axioms OAI.PiExponent.AdmissibleParameters.collision_exceeds_error_sum
#print axioms OAI.PiExponent.OrdinaryComponentRigidity.coordinate_constant_of_persistent_comparison
#print axioms OAI.PiExponent.OrdinaryComponentRigidity.at_most_one_center_of_persistent_comparison
#print axioms OAI.PiExponent.AdmissibleParameters.curveDegreeWeights_zero
#print axioms OAI.PiExponent.AdmissibleParameters.curveDegreeWeights_succ
#print axioms OAI.PiExponent.AdmissibleParameters.curveJetWeights_zero
#print axioms OAI.PiExponent.AdmissibleParameters.curveJetWeights_succ
#print axioms OAI.PiExponent.AdmissibleParameters.curveDegreeWeights_pos
#print axioms OAI.PiExponent.AdmissibleParameters.curveJetWeights_pos
#print axioms OAI.PiExponent.AdmissibleParameters.curveDegreeWeights_cast
#print axioms OAI.PiExponent.AdmissibleParameters.curveJetWeights_cast
#print axioms OAI.PiExponent.AdmissibleParameters.curve_fibre_product_ratio
#print axioms OAI.PiExponent.AdmissibleParameters.curve_product_ratio
#print axioms OAI.PiExponent.AdmissibleParameters.curve_volume
#print axioms OAI.PiExponent.AdmissibleParameters.curve_fibre_volume
#print axioms OAI.PiExponent.AdmissibleParameters.curve_coordinate_ratio
#print axioms OAI.PiExponent.AdmissibleParameters.curve_separated_weight_products
#print axioms OAI.PiExponent.CurveComponentRigidity.residueY_ne_zero
#print axioms OAI.PiExponent.CurveComponentRigidity.coordinate_constant_of_persistent_comparison
#print axioms OAI.PiExponent.CurveComponentRigidity.coordinate_eq_one_of_persistent_comparison
#print axioms OAI.PiExponent.CurveFieldRigidity.mem_coordinateKernel
#print axioms OAI.PiExponent.CurveFieldRigidity.logarithmic_coordinate_eq_one
#print axioms OAI.PiExponent.CurveFieldRigidity.ordinary_coordinate_constant
#print axioms OAI.PiExponent.CurveFieldRigidity.fibre_generates
#print axioms OAI.PiExponent.CurveInequality.excess_implies_zeroth_eq_one
#print axioms OAI.PiExponent.CurveInequality.excess_implies_fibre_coordinate_constant
#print axioms OAI.PiExponent.CurveInequality.no_fibre_excess_of_constant_coordinate
#print axioms OAI.PiExponent.CurveInequality.nonconstant_coordinates
#print axioms OAI.PiExponent.CurveInequality.weighted_curve_inequality
#print axioms OAI.PiExponent.CurveInequality.admissible_weighted_curve_inequality
#print axioms OAI.PiExponent.WeightedCurveRigidity.logarithmic_coordinate_eq_one
#print axioms OAI.PiExponent.WeightedCurveRigidity.ordinary_coordinate_constant
#print axioms OAI.PiExponent.WeightedCurveRigidity.ordinary_at_most_one_center

#check PiDigits.uniform_changes
#print axioms PiDigits.uniform_changes
#check PiDigits.binary_counts
#print axioms PiDigits.binary_counts
#check PiDigits.binary_frequency
#print axioms PiDigits.binary_frequency
#check PiDigits.frequency_bound_limit
#print axioms PiDigits.frequency_bound_limit
#check PiDigits.rational_count
#print axioms PiDigits.rational_count
#check PiDigits.selected_bands
#print axioms PiDigits.selected_bands
#check PiDigits.moving_windows
#print axioms PiDigits.moving_windows
#check PiDigits.binary_lags
#print axioms PiDigits.binary_lags
#check PiDigits.finite_exclusion
#print axioms PiDigits.finite_exclusion
#check PiDigits.affine_distance
#print axioms PiDigits.affine_distance
#check PiDigits.improvement
#print axioms PiDigits.improvement

#print axioms PiExchange.strictPivotOrder
#print axioms PiExchange.rankGapMandatory
#print axioms PiExchange.frameRankGap
#print axioms PiExchange.ordinaryRankGap
#print axioms PiExchange.slice_le_rankScale
#print axioms PiExchange.rankScale_le
#print axioms PiExchange.upper_jet_power
#print axioms PiExchange.zeroth_budget
#print axioms PiExchange.selected_binary_bands
#print axioms PiExchange.sparseWindows_count
#print axioms PiExchange.binary_windows
#print axioms PiExchange.ordinaryContinuous
#print axioms PiExchange.binary_lag_correlation
#print axioms PiExchange.binary_lags_power
#print axioms PiExchange.AffineWord.annihilator
#print axioms PiExchange.recurrence_distance
#print axioms PiExchange.recurrence_distance_power
#print axioms PiExchange.recurrence_order
#print axioms OAI.PiExponent.constant_zeroth_of_rank_comparison
#print axioms OAI.PiExponent.coordinate_constant_of_rank_comparison
