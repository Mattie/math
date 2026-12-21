module

public import GateSuccessor
public import PrimaryGrid
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

@[expose] public section

set_option autoImplicit false
noncomputable section
open FibonacciMass FibonacciPrimary FibonacciSpacing.Numeric Finset
namespace FibonacciMass
instance : Fintype Mode where
  elems := {.eightPos,.sixPos,.eightNeg,.sixNeg,.onePos,.oneNeg,.twoPos,.sixOther}
  complete := by intro x;cases x <;> decide
theorem card_modes : Fintype.card Mode = 8 := by decide
end FibonacciMass

namespace FibFrame.Gates
def cap (n : ℕ) (m : Mode) := ⌊(m.slope:ℝ)*(m.cutoff:ℝ)*(n:ℝ)⌋₊
def radii (n : ℕ) (m : Mode) := (range (cap n m+1)).filter (allowed m)
def cells (n : ℕ) : Finset Cell := univ.biUnion fun m => (radii n m).image (Prod.mk m)

theorem slope_range (m : Mode) : 0 < m.slope ∧ m.slope ≤ 8 := by cases m <;> decide
theorem cutoff_range (m : Mode) : 0 < (m.cutoff:ℝ) ∧ (m.cutoff:ℝ) < (f:ℝ) := by
  cases m <;> norm_num [Mode.cutoff,f,l,a,b,c,FibonacciSpacing.Numeric.e,u,v,z,i]
theorem cap_nonneg (n : ℕ) (m : Mode) : 0 ≤ (m.slope:ℝ)*(m.cutoff:ℝ)*(n:ℝ) := by
  have := (cutoff_range m).1
  positivity

theorem mem_radii {n r : ℕ} {m : Mode} :
    r ∈ radii n m ↔ allowed m r ∧ r ≤ cap n m := by
  simp [radii,and_comm]

theorem mem_cells {n : ℕ} {b : Cell} :
    b ∈ cells n ↔ allowed b.1 b.2 ∧ b.2 ≤ cap n b.1 := by
  rcases b with ⟨m,r⟩
  simp [cells,mem_radii]

theorem mem_cells_real {n : ℕ} {b : Cell} :
    b ∈ cells n ↔ allowed b.1 b.2 ∧ (b.2:ℝ) ≤ (b.1.slope:ℝ)*(b.1.cutoff:ℝ)*(n:ℝ) := by
  rw [mem_cells,cap,Nat.le_floor_iff (cap_nonneg n b.1)]

theorem sum_cells {S : Type*} [AddCommMonoid S] (n : ℕ) (w : Cell → S) :
    ∑ b ∈ cells n, w b = ∑ m : Mode, ∑ r ∈ radii n m, w (m,r) := by
  unfold cells
  rw [sum_biUnion]
  · exact sum_congr rfl fun m _ => sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)
  · intro a _ b _ hab
    apply disjoint_left.mpr
    rintro _ hx hy
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    obtain ⟨s,_,hs⟩ := mem_image.mp hy
    exact hab (Prod.mk.inj hs).1.symm

theorem below_sample {n : ℕ} {b : Cell} (hb : b ∈ cells n) (j : ℕ) :
    b.2 < 2*(gridStart n+j)*b.1.slope := by
  have hn : 0 < n := by
    obtain ⟨ha,hh⟩ := mem_cells.mp hb
    by_contra! hz
    have h : n = 0 := by omega
    simp [h,cap] at hh
    exact ha.1.ne' hh
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := (mem_cells_real.mp hb).2
  have h2 : (f:ℝ)*(n:ℝ)/2 ≤ (gridStart n:ℝ) := Nat.le_ceil _
  have h3 : (b.1.cutoff:ℝ)*(n:ℝ) < 2*((gridStart n:ℝ)+j) := by
    linarith [mul_lt_mul_of_pos_right (cutoff_range b.1).2 hn',
      Nat.cast_nonneg (α := ℝ) j]
  have hs : (0:ℝ) < b.1.slope := by exact_mod_cast (slope_range b.1).1
  rw [mul_assoc] at h1
  have he := h1.trans_lt (mul_lt_mul_of_pos_left h3 hs)
  rw [mul_comm (b.1.slope:ℝ)] at he
  exact_mod_cast he

end FibFrame.Gates
