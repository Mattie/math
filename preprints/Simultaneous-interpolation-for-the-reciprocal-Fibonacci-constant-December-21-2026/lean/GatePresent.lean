module

public import GateChoice
public import GateRing

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace FibFrame.Gates
variable {R : Type*} [CommRing R] [IsDomain R] {M N : Block R}

theorem present_scale {k : R} (hk : k ≠ 0) (hm : present M) : present (M.scale k) := by
  simpa only [present,Block.scale,ne_eq,mul_eq_zero, hk,false_or] using hm

omit [IsDomain R] in
theorem present_left (h : present (M.mul N)) : present M := by
  by_contra hz
  simp only [present,ne_eq,not_or,not_not] at hz
  simp [present,Block.mul,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2] at h

omit [IsDomain R] in
theorem present_right (h : present (M.mul N)) : present N := by
  by_contra hz
  simp only [present,ne_eq,not_or,not_not] at hz
  simp [present,Block.mul,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2] at h

theorem present_mul_right (h : present N) (hd : M.det ≠ 0) : present (M.mul N) := by
  apply present_right (M := M.adj)
  rw [← Block.mul_assoc,Block.adj_mul_own,Block.scale_eye_mul]
  exact present_scale hd h

theorem present_mul_left (h : present M) (hd : N.det ≠ 0) : present (M.mul N) := by
  apply present_left (N := N.adj)
  rw [Block.mul_assoc,Block.mul_own_adj]
  have he : M.mul (Block.eye.scale N.det) = M.scale N.det := by
    simpa only [Block.scale_one,Block.mul_eye,one_mul] using
      Block.scale_mul M Block.eye 1 N.det
  rw [he]
  exact present_scale hd h

theorem present_sequence (A B : ℕ → Block R) (hit : ℕ) (hz : A 0 = Block.eye)
    (hs : ∀ j, A (j+1) = (A j).mul (B j)) (hb : ∀ j, present (B j))
    (hd : ∀ j, (B j).det = 0 ↔ j = hit) (n : ℕ) :
    present (A n) ∧ ((A n).det = 0 ↔ hit < n) := by
  induction n with
  | zero => simp [hz,present,Block.eye,Block.det]
  | succ n ih =>
    rw [hs,Block.det_mul,mul_eq_zero,ih.2,hd]
    refine ⟨?_,by omega⟩
    by_cases h : n = hit
    · exact present_mul_right (hb n) (fun he => by have := ih.2.mp he;omega)
    · exact present_mul_left ih.1 (mt (hd n).mp h)

end FibFrame.Gates
