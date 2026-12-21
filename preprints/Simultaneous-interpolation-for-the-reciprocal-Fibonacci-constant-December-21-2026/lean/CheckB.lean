module

public import RawCode
public import CandidateB

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace FibFrame.Packed

theorem checkB : raw.b.poly = scalar.poly * candidateB.poly := by
  exact Code.eq (p := raw.b) (q := scalar * candidateB) (by decide +kernel)

end FibFrame.Packed
