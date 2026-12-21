module

public import RawCode
public import CandidateC

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace FibFrame.Packed

theorem checkC : raw.c.poly = scalar.poly * candidateC.poly := by
  exact Code.eq (p := raw.c) (q := scalar * candidateC) (by decide +kernel)

end FibFrame.Packed
