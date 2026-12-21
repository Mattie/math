module

public import SampleFactors
public import SampleFrame

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset MeasureScout FibonacciPrimary FibFrame
open FibFrame.Packed (O)

def Pcount (d m : ℕ) : ℕ :=
  (∑ i ∈ range 12, fibHit d (6*m+i+1)) +
  (∑ i ∈ range 16, fibHit d (8*m+i+2))

def Ccount (d m : ℕ) : ℕ := ∑ i ∈ range 14, fibHit d (7*m+i+1)

theorem hit_sum (d a k : ℕ) : (∑ j ∈ range k, fibHit d (a+j+1)) = (a+k)/d-a/d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,show a+(k+1)=a+k+1 by omega,Nat.succ_div]
    have hl : a/d ≤ (a+k)/d := Nat.div_le_div_right (by omega)
    unfold fibHit
    omega

theorem Pcount_floors (d m : ℕ) :
    Pcount d m = (6*(m+2)/d-6*m/d)+( (8*(m+2)+1)/d-(8*m+1)/d ) := by
  unfold Pcount
  rw [hit_sum,show (fun i : ℕ => fibHit d (8*m+i+2)) = (fun i => fibHit d (8*m+1+i+1))
    by funext i; congr 1; omega,hit_sum]
  simp only [show 6*m+12=6*(m+2) by omega,show 8*m+1+16=8*(m+2)+1 by omega]

theorem Ccount_floors (d m : ℕ) :
    Ccount d m = 7*(m+2)/d-7*m/d := by
  unfold Ccount
  rw [hit_sum,show 7*m+14=7*(m+2) by omega]

theorem Pcount_path (d m h : ℕ) :
    (∑ j ∈ range h, Pcount d (m+2*j)) =
      (6*(m+2*h)/d-6*m/d)+((8*(m+2*h)+1)/d-(8*m+1)/d) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,ih,Pcount_floors,show m+2*h+2=m+2*(h+1) by omega]
    have h1 : 6*m/d ≤ 6*(m+2*h)/d := Nat.div_le_div_right (by omega)
    have h2 : 6*(m+2*h)/d ≤ 6*(m+2*(h+1))/d := Nat.div_le_div_right (by omega)
    have h3 : (8*m+1)/d ≤ (8*(m+2*h)+1)/d := Nat.div_le_div_right (by omega)
    have h4 : (8*(m+2*h)+1)/d ≤ (8*(m+2*(h+1))+1)/d :=
      Nat.div_le_div_right (by omega)
    omega

theorem Ccount_path (d m h : ℕ) :
    (∑ j ∈ range h, Ccount d (m+2*j)) = 7*(m+2*h)/d-7*m/d := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,ih,Ccount_floors,show m+2*h+2=m+2*(h+1) by omega]
    have h1 : 7*m/d ≤ 7*(m+2*h)/d := Nat.div_le_div_right (by omega)
    have h2 : 7*(m+2*h)/d ≤ 7*(m+2*(h+1))/d := Nat.div_le_div_right (by omega)
    omega

theorem P_strong {p d B m : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hmB : 8*m+17 ≤ B*d) :
    StrongExponent p (rankExponent p d) (Pcount d m) ((Oorbit m).bigP) := by
  let w := Oorbit m
  have hmain (k : ℕ) (hk : k ≤ 12) :
      StrongExponent p (rankExponent p d)
        ((∑ i ∈ range k,fibHit d (6*m+i+1)) + (∑ i ∈ range k,fibHit d (8*m+i+2)))
        (w.numProd k) := by
    induction k with
    | zero => simpa [Values.numProd] using
        (StrongExponent.of_unit (p:=p) (e:=rankExponent p d) (StrongUnit.of_isUnit isUnit_one))
    | succ k ih =>
      have h6 := fibO_strong (m:=m) (i:=6) (j:=k+1) hd hp hB (by omega) (by omega)
      have h8 := fibO_strong (m:=m) (i:=8) (j:=k+2) hd hp hB (by omega) (by omega)
      rw [sum_range_succ,sum_range_succ, Values.numProd]
      have he :
          ((∑ x ∈ range k, fibHit d (6*m+x+1))+fibHit d (6*m+k+1)) +
            ((∑ x ∈ range k, fibHit d (8*m+x+2))+fibHit d (8*m+k+2)) =
          (fibHit d (6*m+(k+1))+fibHit d (8*m+(k+2))) +
            ((∑ x ∈ range k, fibHit d (6*m+x+1))+(∑ x ∈ range k, fibHit d (8*m+x+2))) := by
        simp only [Nat.add_assoc]
        omega
      rw [he]
      exact (h6.mul h8).mul (ih (by omega))
  have h14 := fibO_strong (m:=m) (i:=8) (j:=14) hd hp hB (by omega) (by omega)
  have h15 := fibO_strong (m:=m) (i:=8) (j:=15) hd hp hB (by omega) (by omega)
  have h16 := fibO_strong (m:=m) (i:=8) (j:=16) hd hp hB (by omega) (by omega)
  have h17 := fibO_strong (m:=m) (i:=8) (j:=17) hd hp hB (by omega) (by omega)
  have hsplit (f : ℕ → ℕ) : (∑ i ∈ range 16, f i) =
      (∑ i ∈ range 12, f i)+f 12+f 13+f 14+f 15 := by
    change (∑ i ∈ range (12+1+1+1+1), f i) = _
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  unfold Pcount
  rw [hsplit]
  change StrongExponent p (rankExponent p d) _ (w.numProd 12 *
    (w.fib 8 14*w.fib 8 15*(w.fib 8 16*w.fib 8 17)))
  have hh := (hmain 12 le_rfl).mul ((h14.mul h15).mul (h16.mul h17))
  have he :
      (∑ i ∈ range 12, fibHit d (6*m+i+1)) +
        ((∑ i ∈ range 12, fibHit d (8*m+i+2))+
          fibHit d (8*m+12+2)+fibHit d (8*m+13+2)+fibHit d (8*m+14+2)+fibHit d (8*m+15+2)) =
      ((∑ i ∈ range 12, fibHit d (6*m+i+1)) + (∑ i ∈ range 12, fibHit d (8*m+i+2))) +
        ((fibHit d (8*m+14)+fibHit d (8*m+15))+(fibHit d (8*m+16)+fibHit d (8*m+17))) := by
    rw [show 8*m+12+2=8*m+14 by omega,show 8*m+13+2=8*m+15 by omega,
      show 8*m+14+2=8*m+16 by omega,show 8*m+15+2=8*m+17 by omega]
    ac_rfl
  rw [he]
  exact hh

theorem C_strong {p d B m : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hmB : 7*m+14 ≤ B*d) :
    StrongExponent p (rankExponent p d) (Ccount d m) ((Oorbit m).bigC) := by
  let w := Oorbit m
  suffices h : ∀ k ≤ 14, StrongExponent p (rankExponent p d)
      (∑ i ∈ range k, fibHit d (7*m+i+1)) (w.denProd k) from h 14 le_rfl
  intro k
  induction k with
  | zero => intro _; simpa [Values.denProd] using
      (StrongExponent.of_unit (p:=p) (e:=rankExponent p d) (StrongUnit.of_isUnit isUnit_one))
  | succ k ih =>
    intro hk
    have h7 := fibO_strong (m:=m) (i:=7) (j:=k+1) hd hp hB (by omega) (by omega)
    rw [sum_range_succ,Values.denProd,add_comm]
    exact (by simpa only [Nat.add_assoc] using h7.mul (ih (by omega)))

theorem left_strong {p d B m : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d) (h5 : ¬p ∣ 5)
    (hB : B < p) (hmB : 8*m+17 ≤ B*d) :
    StrongExponent p (rankExponent p d) (Pcount d m) (scaleLeft m) := by
  have hpc := P_strong hd hp hB hmB
  have hu : StrongUnit p (pointO m) := StrongUnit.of_isUnit (evenPoint ℤ m).isUnit
  have h5u : StrongUnit p (5:O) := fun e => by
    rw [map_ofNat]
    exact unit_nat_mod (e:=e) (new_exponent hd hp).1 h5
  unfold scaleLeft
  simpa only [zero_add] using (StrongExponent.of_unit (e:=rankExponent p d)
    ((hu.pow 295).mul (h5u.pow 7))).mul hpc

theorem right_strong {p d B m : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d) (h5 : ¬p ∣ 5)
    (hB : B < p) (hm : Even m) (hmB : 8*m+17 ≤ B*d) :
    StrongExponent p (rankExponent p d) (Ccount d m+gHit d m) (scaleRight m) :=
  (C_strong hd hp hB (by omega)).mul (G_strong hd hp h5 hB hm (by omega))

end FibonacciSample
