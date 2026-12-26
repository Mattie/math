import CutoffReady
import TrialLattice

namespace PiClose

theorem mixedMinors : MixedMinors :=
  mixedMinors_of_trial fun lat hI b bo => lat.trial_bound hI b bo

end PiClose

#print axioms PiClose.mixedMinors
