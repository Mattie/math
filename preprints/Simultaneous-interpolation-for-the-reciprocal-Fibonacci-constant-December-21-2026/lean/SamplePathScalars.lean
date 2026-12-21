module

public import SamplePathCounts
public import SampleDeterminant
public import SampleLucasFloors

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset FibonacciMass FibonacciPrimary FibFrame MeasureScout.Clearing
open FibFrame.Packed (O)

def countKStart (r : Row) : ℕ :=
  if isSlopeOne r ∨ r.mode = .eightNeg ∨ r.mode = .sixNeg then 1 else 0

def countDet (r : Row) : ℕ := countP r-countG r

theorem per_step_bound {r : Row} {m d B j : ℕ}
    (hB : 14*pathFinish r m d+1 ≤ B*d) (hj : j < depth r m d) :
    8*(pathStart r m d+2*j)+18 ≤ B*d := by
  unfold pathFinish at hB
  omega

theorem K_start_exponent {r : Row} {m d p B : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hp : p ∈ newPrimes d) (hB : B < p) (hma : 14*pathStart r m d+1 ≤ B*d) :
    HasRankExponent p (rankExponent p d) (countKStart r) (multiplier (pathStart r m d):O) := by
  have hpaid := (paid_of_side (hg.startFloor 6 (Or.inl rfl)) (hg.startFloor 7 (Or.inr (Or.inl rfl)))
    (hg.startFloor 8 (Or.inr (Or.inr rfl))) hg.d_pos).trans (paid_table hr.1).1
  have hp' := (new_exponent hg.d_pos hp).1
  have h := multiplier_exponent hg.d_pos hp hB hma
  rw [ite_eq_right hg.startExtra,add_zero] at h
  apply hasRank_nat hp' (multiplier_pos _)
  by_cases hb : paid (pathStart r m d) d
  · have hCond : isSlopeOne r ∨ r.mode = .eightNeg ∨ r.mode = .sixNeg := by
      simpa only [isSlopeOne,or_assoc] using hpaid.mp hb
    have hc : countKStart r = 1 := by simp [countKStart,hCond]
    simpa [hc,hb] using h
  · have hn : ¬(isSlopeOne r ∨ r.mode = .eightNeg ∨ r.mode = .sixNeg) := by
      simpa only [isSlopeOne,or_assoc,hpaid] using hb
    simpa [countKStart,hn,hb] using h

theorem K_finish_exponent {r : Row} {m d p B : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hp : p ∈ newPrimes d) (hB : B < p) (hmb : 14*pathFinish r m d+1 ≤ B*d) :
    HasRankExponent p (rankExponent p d) (1-extraSeven r m d)
      (multiplier (pathFinish r m d):O) := by
  have hp' := (new_exponent hg.d_pos hp).1
  have hcount := multiplier_exponent hg.d_pos hp hB hmb
  have h7 := finish_seven_count hg
  apply hasRank_nat hp' (multiplier_pos _)
  by_cases he : extraSeven r m d = 0
  · have h7' : ((7*pathFinish r m d/d:ℕ):ℤ) = sideFloor r 7 true := by simpa [he] using h7
    have hpaid := (paid_of_side (hg.finishFloor 6 (Or.inl rfl)) h7'
      (hg.finishFloor 8 (Or.inr (Or.inr rfl))) hg.d_pos).mpr (paid_table hr.1).2
    simpa [he,hpaid,hg.finishExtra] using hcount
  · have he' : extraSeven r m d = 1 := by have := extraSeven_le r m d; omega
    have hmode : r.mode = .twoPos := by by_contra hn; simp [extraSeven,hn] at he'
    have h7' : ((7*pathFinish r m d/d:ℕ):ℤ) = sideFloor r 7 true+1 := by simpa [he'] using h7
    have hpaid := lucas_paid_finish hmode hr.1 (hg.finishFloor 6 (Or.inl rfl))
      (hg.finishFloor 8 (Or.inr (Or.inr rfl))) h7'
    simpa [he',hpaid,hg.finishExtra] using hcount

theorem scale_path_left {r : Row} {m d p B : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hp : p ∈ newPrimes d) (h5 : ¬p ∣ 5) (hB : B < p) (hmb : 14*pathFinish r m d+1 ≤ B*d) :
    StrongExponent p (rankExponent p d) (countP r) (pathLeft (pathStart r m d) (depth r m d)) := by
  rw [← path_P_count hr hg]
  exact StrongExponent.prod _ _ _ fun j hj => left_strong hg.d_pos hp h5 hB
    (by have := per_step_bound hmb (mem_range.mp hj); omega)

theorem scale_path_right {r : Row} {m d p B : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hacc : accepted r d) (hp : p ∈ newPrimes d) (h5 : ¬p ∣ 5) (hB : B < p)
    (hmb : 14*pathFinish r m d+1 ≤ B*d) :
    StrongExponent p (rankExponent p d) (countC r+extraSeven r m d+countG r)
      (pathRight (pathStart r m d) (depth r m d)) := by
  rw [← path_C_count hr hg,← path_G_count hr hg hacc,← sum_add_distrib]
  exact StrongExponent.prod _ _ _ fun j hj => right_strong hg.d_pos hp h5 hB
    (hg.start_even.add (even_two.mul_right _))
    (by have := per_step_bound hmb (mem_range.mp hj); omega)

theorem path_det_exponent {r : Row} {m d p B : ℕ} (hr : r.Valid) (hg : PathGeometry r m d)
    (hacc : accepted r d) (hp : p ∈ newPrimes d) (h5 : ¬p ∣ 5) (hB : B < p)
    (hmb : 14*pathFinish r m d+1 ≤ B*d) :
    StrongExponent p (rankExponent p d) (countDet r)
      (pathBlock (pathStart r m d) (depth r m d)).det := by
  apply determinant_path_strong hg.d_pos hp h5 hB hg.start_even
    (fun j hj => per_step_bound hmb (mem_range.mp hj))
  rw [sum_add_distrib,path_P_count hr hg,path_G_count hr hg hacc,path_L_count hr hg hacc]
  have h : countG r ≤ countP r := by
    by_cases ht : r.mode = .twoPos
    · have hh : halfModes r := Or.inr ht
      simp [countG,countP,ht,hh]
    · simp [countG,ht]
  unfold countDet
  omega

theorem scalar_case_table (r : Row) :
    (countP r+countKStart r,countC r+countG r+1,countDet r) =
    match r.mode with
    | .onePos | .oneNeg => (3,2,2)
    | .twoPos => (2,2,1)
    | .eightNeg | .sixNeg => (2,1,1)
    | _ => (1,1,1) := by
  cases h : r.mode <;> simp [h,countP,countC,countG,countDet,countKStart,isSlopeOne,halfModes]

end FibonacciSample
