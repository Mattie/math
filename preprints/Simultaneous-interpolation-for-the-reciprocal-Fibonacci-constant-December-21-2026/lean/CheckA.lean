module

public import RawCode
public import CandidateA

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace FibFrame.Packed

theorem checkA : raw.a.poly = scalar.poly * candidateA.poly := by
  exact Code.eq (p := raw.a) (q := scalar * candidateA) (by decide +kernel)

end FibFrame.Packed
