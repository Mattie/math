module

public import RawCode
public import CandidateD

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace FibFrame.Packed

theorem checkD : raw.d.poly = scalar.poly * candidateD.poly := by
  exact Code.eq (p := raw.d) (q := scalar * candidateD) (by decide +kernel)

end FibFrame.Packed
