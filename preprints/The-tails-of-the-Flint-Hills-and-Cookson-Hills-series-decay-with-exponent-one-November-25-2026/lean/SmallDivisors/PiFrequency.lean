module

public import SmallDivisors.Frequent
public import SmallDivisors.TailExponent
import PiPowers

public section

namespace SmallDivisors

open OAI.PiExponent

/-- The period theorem specializes directly to the reciprocal frequency
of both series. -/
theorem hasPowerLowerBound_inv_pi : HasPowerLowerBound (1 / Real.pi) := by
  rw [one_div]
  apply hasPowerLowerBound_of_eventualLowerBound irrational_pi.inv
  apply eventualLowerBound_of_frequent_exponent irrational_pi.inv
  simpa only [zpow_neg_one] using CurvePeriodReplay.pi_zpow_exponent (-1) (by decide)

/-- The same specialization at one gives the reduced-fraction statement
used when instantiating the general shifted theorem with frequency π. -/
theorem pi_irrationalityExponent_eq_two : irrationalityExponent Real.pi = 2 := by
  apply irrationalityExponent_eq_two_of_eventualLowerBound irrational_pi
  apply eventualLowerBound_of_frequent_exponent irrational_pi
  simpa only [zpow_one] using CurvePeriodReplay.pi_zpow_exponent 1 (by decide)

end SmallDivisors
