module

public import SampleCounts

@[expose] public section

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
noncomputable section
namespace FibonacciSample
open Finset Polynomial FibonacciPrimary FibFrame
open FibFrame.Packed

theorem interval_strong {p d B m i j n : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (hB : B < p) (hm : Even m) (hj : 0 < j)
    (hmB : i*m+j+n ≤ B*d) :
    StrongExponent p (rankExponent p d) (∑ k ∈ range n,fibHit d (i*m+(j+k)))
      (evalAt m (interval i j n).poly) := by
  induction n with
  | zero => simpa [interval,evalAt] using
      (StrongExponent.of_unit (p:=p) (e:=rankExponent p d) (StrongUnit.of_isUnit (x:=(1:O)) isUnit_one))
  | succ n ih =>
    rw [sum_range_succ]
    have hx : StrongUnit p ((pointO m)^i) := (StrongUnit.of_isUnit (evenPoint ℤ m).isUnit).pow _
    have hδ := delta_strong (new_exponent hd hp).1 h5
    have hu := StrongExponent.of_unit (e:=rankExponent p d) (hx.mul hδ)
    have hf := fibO_strong (m:=m) (i:=i) (j:=j+n) hd hp hB (by omega) (by omega)
    have hv : evalAt m (F i (j+n) i).poly = (pointO m)^i*delta ℤ*(Oorbit m).fib i (j+n) := by
      exact (specO m hm).run_F i (j+n) i le_rfl
    rw [interval,Code.poly_mul,map_mul,hv]
    have hF : StrongExponent p (rankExponent p d) (fibHit d (i*m+(j+n)))
        ((pointO m)^i*delta ℤ*(Oorbit m).fib i (j+n)) := by
      simpa only [zero_add] using hu.mul hf
    exact (ih (by omega)).mul hF

theorem determinant_scaled_eq (m : ℕ) :
    (evalAt m common.poly)^2*(stepBlock m).det =
      (pointO m)^389*evalAt m (L 1 1 1).poly*evalAt m (interval 6 1 12).poly*
        evalAt m (interval 8 2 16).poly := by
  have h := congrArg (evalAt m) primitive_det
  change evalAt m (_ * _) = evalAt m (_ * _) at h
  rw [map_mul,map_pow,Block.map_det,map_mul,map_mul,map_mul,map_pow] at h
  have hx : evalAt m X = pointO m := eval_X
  rw [hx] at h
  exact h

def rawDetAt (m : ℕ) : O :=
  (pointO m)^389*evalAt m (L 1 1 1).poly*evalAt m (interval 6 1 12).poly*
    evalAt m (interval 8 2 16).poly

theorem determinant_scaled_strong {p d B m : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (hB : B < p) (hm : Even m) (hmB : 8*m+18 ≤ B*d) :
    StrongExponent p (rankExponent p d) (Pcount d m+lucHit d (m+1))
      ((evalAt m common.poly)^2*(stepBlock m).det) := by
  have h6 := interval_strong (m:=m) (i:=6) (j:=1) (n:=12) hd hp h5 hB hm (by decide) (by omega)
  have h8 := interval_strong (m:=m) (i:=8) (j:=2) (n:=16) hd hp h5 hB hm (by decide) (by omega)
  have hu : StrongUnit p (pointO m) := StrongUnit.of_isUnit (evenPoint ℤ m).isUnit
  have hL := (StrongExponent.of_unit (e:=rankExponent p d) hu).mul
    (lucO_strong (m:=m) (i:=1) (j:=1) hd hp hB (by omega) (by omega))
  have hLeq : evalAt m (L 1 1 1).poly = pointO m*(Oorbit m).lucas 1 1 := by
    have h := (specO m hm).run_L 1 1 1 le_rfl
    rw [pow_one] at h
    exact h
  have hX := StrongExponent.of_unit (e:=rankExponent p d) (hu.pow 389)
  rw [determinant_scaled_eq,hLeq]
  have H := ((hX.mul hL).mul h6).mul h8
  unfold Pcount
  simp only [Nat.add_left_comm,Nat.add_assoc,Nat.add_comm,one_mul,zero_add] at H ⊢
  exact H

def gPath (m h : ℕ) : O := ∏ j ∈ range h, evalAt (m+2*j) common.poly

theorem determinant_path_eq (m h : ℕ) :
    (gPath m h)^2*(pathBlock m h).det = ∏ j ∈ range h, rawDetAt (m+2*j) := by
  induction h with
  | zero => simp [gPath,pathBlock]
  | succ h ih =>
    simp only [gPath,pathBlock,prod_range_succ,mul_pow,Block.det_mul]
    change (gPath m h)^2 * (evalAt (m+2*h) common.poly)^2 *
      ((stepBlock (m+2*h)).det * (pathBlock m h).det) = _
    calc
      _ = ((gPath m h)^2*(pathBlock m h).det) *
          ((evalAt (m+2*h) common.poly)^2*(stepBlock (m+2*h)).det) := by ring
      _ = _ := by rw [ih,determinant_scaled_eq]; rfl

theorem determinant_path_strong {p d B m h a : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (hB : B < p) (hm : Even m)
    (hmB : ∀ j ∈ range h, 8*(m+2*j)+18 ≤ B*d)
    (hcount :
      (∑ j ∈ range h, (Pcount d (m+2*j) + lucHit d (m+2*j+1))) =
      ((∑ j ∈ range h,gHit d (m+2*j))+(∑ j ∈ range h,gHit d (m+2*j)))+a) :
    StrongExponent p (rankExponent p d) a ((pathBlock m h).det) := by
  have hg : StrongExponent p (rankExponent p d) (∑ j ∈ range h, gHit d (m+2*j)) (gPath m h) := by
    unfold gPath
    exact StrongExponent.prod _ _ _ fun j hj => G_strong hd hp h5 hB
      (hm.add (even_two.mul_right _)) (by have := hmB j hj; omega)
  have hd' := StrongExponent.prod (range h) (fun j => Pcount d (m+2*j)+lucHit d (m+2*j+1))
    (fun j => rawDetAt (m+2*j)) fun j hj => by
      rw [rawDetAt,← determinant_scaled_eq]
      exact determinant_scaled_strong hd hp h5 hB (hm.add (even_two.mul_right _)) (hmB j hj)
  rw [hcount] at hd'
  have hg' := hg.mul hg
  rw [← sq] at hg'
  exact StrongExponent.cancel (new_exponent hd hp).1 hg' hd' (determinant_path_eq m h)

end FibonacciSample
