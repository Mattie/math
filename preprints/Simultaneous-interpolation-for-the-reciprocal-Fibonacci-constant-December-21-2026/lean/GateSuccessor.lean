module

public import GateMatrix

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Polynomial Thin FibonacciMass
namespace FibFrame.Gates
open Packed

def next (m : Mode) (r : ℕ) : ℕ :=
  if m.positive then r + 2*m.slope else r - 2*m.slope

def continues (m : Mode) (r : ℕ) : Prop := m.positive ∨ 2*m.slope < r

theorem next_allowed {m : Mode} {r : ℕ} (hr : allowed m r) (hc : continues m r) :
    allowed m (next m r) := by
  cases m <;> simp [next,Mode.positive,Mode.slope,allowed,continues] at hr hc ⊢ <;> omega

theorem next_index {m : Mode} {r : ℕ} (hr : allowed m r) (hc : continues m r) :
    index m (next m r) = index m r := by
  cases m <;> simp [next,Mode.positive,Mode.slope,allowed,continues,start,index] at hr hc ⊢ <;> omega

theorem next_shift {m : Mode} {r : ℕ} (hr : allowed m r) (hc : continues m r) :
    shift m (next m r) = shift m r + 1 := by
  have ha := next_allowed hr hc
  have hi := next_index hr hc
  cases hp : m.positive
  · have h := (turn_neg hr hp).2
    have h' := (turn_neg ha hp).2
    simp only [shift,hp,Bool.false_eq_true,ite_false]
    cases m <;> simp [Mode.slope,next,Mode.positive] at h h' hi hp ⊢ <;>
      simp [continues,Mode.positive,Mode.slope] at hc <;> omega
  · have h := (turn_pos hr hp).2.2
    have h' := (turn_pos ha hp).2.2
    simp only [shift,hp,ite_true]
    cases m <;> simp [Mode.slope,next,Mode.positive] at h h' hi hp ⊢ <;> omega

theorem next_height {m : Mode} {r : ℕ} (hc : continues m r) :
    if m.positive then height m (next m r) = height m r + 1
      else height m r = height m (next m r) + 1 := by
  cases m <;> simp [Mode.positive,continues,next,Mode.slope,height] at hc ⊢ <;> omega

theorem divides_next {m : Mode} {r : ℕ} (hr : allowed m r) (hc : continues m r) :
    G m r ∣ rotate 1 (G m (next m r)) := by
  have hu : IsUnit (C ((τ^shift m r)^degree m r)) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (zpow_ne_zero _ τ_ne))).map C
  have hn := next_allowed hr hc
  have hd : rotate (shift m r) (G m r) ∣ rotate (shift m r) (rotate 1 (G m (next m r))) := by
    rw [rotate_add,add_comm,← next_shift hr hc,translate hr,translate hn,cell,cell,
      next_index hr hc,hu.mul_left_dvd]
    exact dvd_mul_left _ _
  have ht := map_dvd (rotate (-shift m r)) hd
  rwa [rotate_inverse,rotate_inverse] at ht

end FibFrame.Gates
