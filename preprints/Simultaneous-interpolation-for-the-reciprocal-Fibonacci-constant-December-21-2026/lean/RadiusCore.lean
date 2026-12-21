module

public import Flags
public import ScaleDefs
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Packed Polynomial Finset FibonacciMass
open FibonacciSpacing.Numeric

abbrev RootIndex (n : ℕ) := Σ b : (cells n : Type), Fin (poly b.val.1 b.val.2).natDegree

def radius (b : Cell) : ℝ := (b.2:ℝ)/(b.1.slope:ℝ)
def radial {n : ℕ} (i : RootIndex n) := radius i.1.val
def band (n : ℕ) (positive : Bool) : Finset (RootIndex n) :=
  univ.filter fun i => i.1.val.1.positive = positive

theorem radius_cap {n : ℕ} {b : Cell} (hb : b ∈ cells n) :
    0 < radius b ∧ radius b ≤ (b.1.cutoff:ℝ)*(n:ℝ) := by
  have hs : 0 < (b.1.slope:ℝ) := by exact_mod_cast (slope_range b.1).1
  obtain ⟨ha,hb⟩ := mem_cells_real.mp hb
  have hr : 0 < (b.2:ℝ) := by exact_mod_cast ha.1
  refine ⟨div_pos hr hs,(div_le_iff₀ hs).mpr ?_⟩
  convert hb using 1; ring

theorem radial_pos {n : ℕ} (i : RootIndex n) : 0 < radial i := (radius_cap i.1.property).1

theorem radial_le_n {n : ℕ} (i : RootIndex n) : radial i ≤ (n:ℝ) := by
  refine (radius_cap i.1.property).2.trans ?_
  have h : (i.1.val.1.cutoff:ℝ) ≤ 1 := (cutoff_range _).2.le.trans (by norm_num [f,l])
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)

def rowWeight (m : Mode) (r : ℕ) : ℕ := if allowed m r then degree m r else 0

def periodWeight (m : Mode) : ℕ := ∑ i ∈ range 12, rowWeight m (i+1)

theorem rowWeight_period (m : Mode) (r : ℕ) (hr : 0 < r) :
    rowWeight m (r+12) = rowWeight m r := by
  have h2 : 2 ∣ r+12 ↔ 2 ∣ r := by omega
  have h4 : 4 ∣ r+12 ↔ 4 ∣ r := by omega
  have hmod3 : (r+12)%3 = r%3 := by omega
  have hmod4 : (r+12)%4 = r%4 := by omega
  cases m <;> simp [rowWeight,allowed,degree,step,divisor,split,cut,Mode.slope,
    h2,h4,hmod3,hmod4,hr,show 0 < r+12 by omega]

theorem rowWeight_block (m : Mode) (i r : ℕ) :
    rowWeight m (12*i+(r+1)) = rowWeight m (r+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 12*(i+1)+(r+1)=12*i+(r+1)+12 by omega,rowWeight_period m _ (by omega),ih]

def modeDensity : Mode → ℕ
  | .eightPos => 96
  | .sixPos => 48
  | .eightNeg => 24
  | .sixNeg => 4
  | .onePos | .oneNeg => 2
  | .twoPos => 1
  | .sixOther => 12

theorem modeDensity_check (m : Mode) : m.slope*periodWeight m = 12*modeDensity m := by
  cases m <;> decide +kernel

theorem sum_band {R : Type*} [AddCommMonoid R] (n : ℕ) (positive : Bool) (F : Cell → R) :
    (∑ i ∈ band n positive, F i.1.val) =
      ∑ m : Mode, if m.positive = positive then
        ∑ r ∈ radii n m, (degree m r) • F (m,r) else 0 := by
  classical
  unfold band
  rw [sum_filter,Fintype.sum_sigma' (fun (b : (cells n : Type)) (_ : Fin (poly b.val.1 b.val.2).natDegree) =>
    if b.val.1.positive = positive then F b.val else 0)]
  have he (b : (cells n : Type)) :
      (∑ j : Fin (poly b.val.1 b.val.2).natDegree,
        if b.val.1.positive = positive then F b.val else 0) =
        if b.val.1.positive = positive then (degree b.val.1 b.val.2) • F b.val else 0 := by
    split <;> simp_all [natDegree_poly]
  simp_rw [he]
  change (∑ b ∈ (cells n).attach, if b.val.1.positive = positive then degree b.val.1 b.val.2 • F b.val else 0) = _
  rw [sum_attach (cells n) (fun b => if b.1.positive = positive then degree b.1 b.2 • F b else 0)]
  rw [sum_cells]
  exact sum_congr rfl fun m _ => by split <;> simp_all

def prefixMoment (m : Mode) (R k : ℕ) : ℝ :=
  ∑ r ∈ range R, (rowWeight m (r+1):ℝ) * ((r+1:ℕ):ℝ)^k

theorem prefixMoment_mono (m : Mode) (k : ℕ) : Monotone fun R => prefixMoment m R k := by
  intro R S h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => by positivity

theorem prefixMoment_cells (m : Mode) (R k : ℕ) :
    prefixMoment m R k = ∑ r ∈ range (R+1), (rowWeight m r:ℝ)*(r:ℝ)^k := by
  rw [sum_range_succ']
  simp [prefixMoment,rowWeight,allowed]

theorem sum_radial_pow (n k : ℕ) (positive : Bool) :
    (∑ i ∈ band n positive, radial i ^ k) =
      ∑ m : Mode, if m.positive = positive then prefixMoment m (cap n m) k/(m.slope:ℝ)^k else 0 := by
  rw [show (∑ i ∈ band n positive, radial i ^ k) = ∑ i ∈ band n positive, radius i.1.val^k by rfl,
    sum_band n positive (fun b => radius b^k)]
  apply sum_congr rfl
  intro m _
  split
  · rw [radii,sum_filter,prefixMoment_cells,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro r _
    by_cases hr : allowed m r
    · simp [hr,rowWeight,nsmul_eq_mul,radius,mul_pow,inv_pow,div_eq_mul_inv,mul_assoc]
    · simp [hr,rowWeight]
  · rfl

end FibFrame.Gates
