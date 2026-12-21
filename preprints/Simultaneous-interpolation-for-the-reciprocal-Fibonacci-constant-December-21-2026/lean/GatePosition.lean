module

public import GateForm

@[expose] public section

/- All singular steps are indexed in a single interval of 48 integers.
Each transfer shift translates this interval by 48. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
open FibonacciMass
namespace FibFrame.Gates

def start (m : Mode) := if m.slope = 8 then 2 else 1
def index (m : Mode) (r : ℕ) :=
  let k := 2*m.slope
  if m.positive then start m + (k-((r+start m)%k))%k
  else start m + (r-start m)%k

def height (m : Mode) (r : ℕ) := r/(2*m.slope) + 2
def turn (m : Mode) (r : ℕ) :=
  if m.positive then (r+index m r)/(2*m.slope) else (r-index m r)/(2*m.slope)

def shift (m : Mode) (r : ℕ) : ℤ :=
  if m.positive then (turn m r:ℤ) else -(turn m r:ℤ)

def primary : Mode → Mode
  | .oneNeg => .onePos
  | m => m

abbrev Cell := Mode × ℕ
def cell (m : Mode) (r : ℕ) : Cell := (primary m,index m r)
def depth (b : Cell) := 24*b.2/b.1.slope

def Window (b : Cell) : Prop := b.1 ≠ .oneNeg ∧ allowed b.1 b.2 ∧
    start b.1 ≤ b.2 ∧ b.2 < start b.1 + 2*b.1.slope

instance (b : Cell) : Decidable (Window b) := by unfold Window; infer_instance

theorem index_bounds {m : Mode} {r : ℕ} (hr : allowed m r) :
    start m ≤ index m r ∧ index m r < start m + 2*m.slope ∧ allowed m (index m r) := by
  cases m <;> simp [start,index,Mode.positive,Mode.slope,allowed] at hr ⊢ <;> omega

theorem turn_pos {m : Mode} {r : ℕ} (hr : allowed m r) (hp : m.positive) :
    0 < turn m r ∧ turn m r ≤ height m r ∧ r + index m r = 2 * m.slope * turn m r := by
  cases m <;> simp [turn,start,index,height,Mode.positive,Mode.slope,allowed] at hp hr ⊢ <;> omega

theorem turn_neg {m : Mode} {r : ℕ} (hr : allowed m r) (hp : m.positive = false) :
    turn m r < height m r ∧ index m r + 2*m.slope*turn m r = r := by
  cases m <;> simp [turn,start,index,height,Mode.positive,Mode.slope,allowed] at hp hr ⊢ <;> omega

theorem index_congruent {m : Mode} {r : ℕ} (hr : allowed m r) :
    cut m (index m r) = cut m r ∧ split m (index m r) = split m r ∧
    minus m (index m r) = minus m r := by
  suffices a : (2 ∣ index m r ↔ 2 ∣ r) ∧ (4 ∣ index m r ↔ 4 ∣ r) ∨
      m.slope = 1 by
    have h₃ (hk : m.slope = 6) : index m r % 3 = 0 ↔ r % 3 = 0 := by
      cases he : m.positive
      · have h := (turn_neg hr he).2
        rw [hk] at h
        omega
      · have h := (turn_pos hr he).2.2
        rw [hk] at h
        omega
    cases m <;> simp [Mode.slope,cut,split,minus] at a h₃ ⊢ <;> simp_all
  cases he : m.positive
  · have h := (turn_neg hr he).2
    cases m <;> simp [Mode.slope] at h ⊢ <;> omega
  · have h := (turn_pos hr he).2.2
    cases m <;> simp [Mode.slope] at h ⊢ <;> omega

theorem window_cell {m : Mode} {r : ℕ} (hr : allowed m r) : Window (cell m r) := by
  obtain ⟨h₁,h₂,h₃⟩ := index_bounds hr
  cases m <;> simp [Window,cell,primary,Mode.slope,allowed,start] at h₁ h₂ h₃ ⊢ <;> omega

theorem depth_bounds {b : Cell} (hb : Window b) :
    4 ≤ depth b ∧ depth b ≤ 51 ∧ depth b * b.1.slope = 24*b.2 := by
  rcases b with ⟨m,i⟩
  cases m <;> simp [Window,depth,start,allowed,Mode.slope] at hb ⊢ <;> omega

theorem primary_slope (m : Mode) : (primary m).slope = m.slope := by cases m <;> rfl

theorem level {m : Mode} {r : ℕ} (hr : allowed m r) :
    ((depth (cell m r):ℤ) - 48*shift m r) * m.slope =
      (if m.positive then -(24*r:ℤ) else (24*r:ℤ)) := by
  have h : depth (cell m r) * m.slope = 24*index m r := by
    simpa only [cell,primary_slope] using (depth_bounds (window_cell hr)).2.2
  have h' : (depth (cell m r):ℤ) * m.slope = 24*index m r := by exact_mod_cast h
  cases he : m.positive
  · have hh : (index m r:ℤ) + 2*m.slope*turn m r = r := by exact_mod_cast (turn_neg hr he).2
    simp only [shift,he,Bool.false_eq_true,ite_false]
    linear_combination h' + 24 * hh
  · have hh : (r:ℤ) + index m r = 2*m.slope*turn m r := by exact_mod_cast (turn_pos hr he).2.2
    simp only [shift,he,ite_true]
    linear_combination h' + 24 * hh

end FibFrame.Gates
