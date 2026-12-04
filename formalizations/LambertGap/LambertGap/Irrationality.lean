import LambertGap.UnequalSignedDegree
import LambertGap.UnequalRealAxis

/-! The irrationality range and both rational-base examples in the paper. -/
namespace LambertGap

theorem irrationalityInWiderRange : IrrationalityInWiderRange :=
  RootLocal.irrationalityInWiderRange_of_estimates
    RootLocal.unequalRealAxisEstimate RootLocal.unequalSignedDegreeEstimate

theorem irrational_fortySixOverNine : Irrational (lambertValue ((46 : ℝ)/9)) :=
  (witnesses_of_irrationalityInWiderRange irrationalityInWiderRange).1

theorem irrational_threeThirtyThreeOverTwentyEight : Irrational (lambertValue ((333 : ℝ)/28)) :=
  (witnesses_of_irrationalityInWiderRange irrationalityInWiderRange).2

end LambertGap
