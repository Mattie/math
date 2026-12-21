module

public import RawCode
public import CandidateA
public import CandidateB
public import CandidateC
public import CandidateD

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
noncomputable section

namespace FibFrame.Packed
open Code

def primitiveCode : Four := ⟨candidateA,candidateB,candidateC,candidateD⟩

def interval (i j : ℕ) : ℕ → Code
  | 0 => 1
  | n+1 => interval i j n * F i (j+n) i

def primitiveProduct := term 389 * L 1 1 1 * interval 6 1 12 * interval 8 2 16

theorem primitive_det_code :
    common.poly ^ 2 * primitiveCode.det.poly = primitiveProduct.poly := by
  rw [sq]
  exact Code.eq (p := common * common * primitiveCode.det) (q := primitiveProduct)
    (by decide +kernel)

end FibFrame.Packed
