module

public import SampleStride
public import SampleValuation
public import SampleLucas
public import SampleGate

@[expose] public section

noncomputable section
namespace FibonacciSample
open Finset Polynomial MeasureScout Thin FibFrame FibonacciPrimary
open FibFrame.Packed (O)

def fibHit (d j : ℕ) : ℕ := if d ∣ j then 1 else 0
def lucHit (d j : ℕ) : ℕ := if d ∣ 2*j ∧ ¬d ∣ j then 1 else 0

theorem fib_strong {p d B j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hj : j ≤ B*d) (hj0 : 0 < j) :
    StrongExponent p (rankExponent p d) (fibHit d j) (Nat.fib j:O) := by
  apply StrongExponent.of_nat (new_exponent hd hp).1 (Nat.fib_pos.mpr hj0)
  rw [fib_exponent_in_window hd hp hB hj hj0]
  unfold fibHit
  split <;> simp

theorem luc_strong {p d B j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hj : 2*j ≤ B*d) (hj0 : 0 < j) :
    StrongExponent p (rankExponent p d) (lucHit d j) (lucasNat j:O) := by
  apply StrongExponent.of_nat (new_exponent hd hp).1 lucasNat_pos
  rw [lucas_exponent_in_window hd hp hB hj hj0]
  unfold lucHit
  split <;> simp

theorem delta_strong {p : ℕ} (hp : p.Prime) (h5 : ¬p ∣ 5) :
    StrongUnit p (delta ℤ) := by
  intro e
  have hδ : reduce p e (delta ℤ) = delta (ZMod (p^e)) := by
    unfold delta beta
    change reduce p e (FibFrame.Packed.alpha-(1-FibFrame.Packed.alpha)) = _
    rw [map_sub,map_sub,map_one,reduce_alpha]
  rw [hδ]
  exact delta_unit_mod hp h5

theorem nat_fib_incl (n : ℕ) : goldenOrderIncl (Nat.fib n:O) = (F n:GoldenField) := by
  simp [F]

theorem lucasNat_incl {j : ℕ} (hj : 0 < j) :
    goldenOrderIncl (lucasNat j:O) = (luc j:GoldenField) := by
  unfold lucasNat luc F
  push_cast
  rw [map_add,map_natCast,map_natCast]
  have hh : (Nat.fib (j+1):GoldenField) = (Nat.fib (j-1):GoldenField)+Nat.fib j :=
    by exact_mod_cast Nat.fib_add_one hj.ne'
  linear_combination -hh

theorem fibO_strong {p d B m i j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hj : i*m+j ≤ B*d) (hj0 : 0 < i*m+j) :
    StrongExponent p (rankExponent p d) (fibHit d (i*m+j)) ((Oorbit m).fib i j) := by
  have hu : StrongUnit p ((-1:O)^(i*(m/2))) := (StrongUnit.of_isUnit isUnit_one.neg).pow _
  simpa only [zero_add,Oorbit] using (StrongExponent.of_unit (e:=rankExponent p d) hu).mul
    (fib_strong hd hp hB hj hj0)

theorem lucO_strong {p d B m i j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hj : 2*(i*m+j) ≤ B*d) (hj0 : 0 < i*m+j) :
    StrongExponent p (rankExponent p d) (lucHit d (i*m+j)) ((Oorbit m).lucas i j) := by
  have hu : StrongUnit p ((-1:O)^(i*(m/2))) := (StrongUnit.of_isUnit isUnit_one.neg).pow _
  have he : (Oorbit m).lucas i j = (-1:O)^(i*(m/2))*(lucasNat (i*m+j):O) := by
    apply FibFrame.Packed.incl_injective
    have hx := congrArg (fun w : Values GoldenField => w.lucas i j) (Oorbit_incl m)
    change goldenOrderIncl ((Oorbit m).lucas i j) =
      ((FibFrame.orbit m).lucas i j:GoldenField) at hx
    rw [hx,map_mul,map_pow,map_neg,map_one,lucasNat_incl hj0]
    simp [orbit,e]
  rw [he]
  simpa only [zero_add] using (StrongExponent.of_unit (e:=rankExponent p d) hu).mul
    (luc_strong hd hp hB hj hj0)

theorem specO (m : ℕ) (hm : Even m) :
    FibFrame.Packed.Specializes (RingHom.id O) (pointO m) (delta ℤ) (Oorbit m) := by
  have hs := FibFrame.Packed.chart_spec goldenOrderIncl goldenAlpha_sq FibFrame.Packed.incl_alpha
    (point_ne goldenAlpha_sq m)
  rw [chart_orbit goldenAlpha_sq m hm.two_dvd,← Oorbit_incl] at hs
  have hd : goldenOrderIncl (delta ℤ) = FibFrame.delta goldenAlpha := by
    unfold delta beta FibFrame.delta
    change goldenOrderIncl (FibFrame.Packed.alpha-(1-FibFrame.Packed.alpha)) = _
    rw [map_sub,map_sub,map_one,FibFrame.Packed.incl_alpha]
    ring
  constructor
  · intro i j
    apply FibFrame.Packed.incl_injective
    simpa only [map_mul,map_pow,map_sub,RingHom.id_apply,pointO_incl,hd,Values.map] using hs.fib i j
  · intro i j
    apply FibFrame.Packed.incl_injective
    simpa only [map_mul,map_pow,map_add,RingHom.id_apply,pointO_incl,Values.map] using hs.lucas i j

theorem one_sub_strong {p d B j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d) (h5 : ¬p ∣ 5)
    (hB : B < p) (hj : j ≤ B*d) (hj0 : 0 < j) :
    StrongExponent p (rankExponent p d) (fibHit d j) (1-↑(ratioU ℤ ^ j) : O) := by
  let U := (alphaU ℤ)^j
  have hu : StrongUnit p (U:O) := StrongUnit.of_isUnit U.isUnit
  have hF := (fib_strong hd hp hB hj hj0).mul
    (StrongExponent.of_unit (e:=rankExponent p d) (delta_strong (new_exponent hd hp).1 h5))
  have he := ratioU_pow_sub ℤ j
  exact StrongExponent.cancel (new_exponent hd hp).1 (StrongExponent.of_unit hu)
    (by simpa only [zero_add,add_zero] using hF) he

theorem ratioU_pow_add {j : ℕ} (hj : 0 < j) :
    (↑(alphaU ℤ^j):O)*(1+↑(ratioU ℤ^j)) = (lucasNat j:O) := by
  have he : alphaU ℤ^j*(ratioU ℤ)^j = betaU ℤ^j := by
    rw [← mul_pow,ratioU]
    congr 1
  rw [mul_add,mul_one,← Units.val_mul,he]
  apply FibFrame.Packed.incl_injective
  rw [lucasNat_incl hj]
  simp only [Units.val_pow_eq_pow_val, map_add,map_pow]
  change goldenOrderIncl FibFrame.Packed.alpha ^ j + goldenOrderIncl FibFrame.Packed.beta ^ j = _
  rw [FibFrame.Packed.incl_alpha,FibFrame.Packed.incl_beta]
  exact (luc_binet goldenAlpha_sq j).symm

theorem one_add_strong {p d B j : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (hB : B < p) (hj : 2*j ≤ B*d) (hj0 : 0 < j) :
    StrongExponent p (rankExponent p d) (lucHit d j) (1+↑(ratioU ℤ ^ j) : O) := by
  let U := (alphaU ℤ)^j
  have hu : StrongUnit p (U:O) := StrongUnit.of_isUnit U.isUnit
  exact StrongExponent.cancel (new_exponent hd hp).1 (StrongExponent.of_unit hu)
    (by simpa only [zero_add] using luc_strong hd hp hB hj hj0) (ratioU_pow_add hj0)

theorem point_ratio_cancel {m : ℕ} (hm : Even m) (k j : ℕ) :
    (pointO m)^(2*k)*↑(ratioU ℤ^(k*m+j)) = (↑(ratioU ℤ^j):O) := by
  unfold pointO
  rw [← Units.val_pow_eq_pow_val,← Units.val_mul]
  apply congrArg (fun u : (Golden ℤ)ˣ => (u:O))
  have h := evenPoint_square (R:=ℤ) hm
  rw [zpow_ofNat] at h
  rw [pow_mul,h,← zpow_natCast,← zpow_mul,← zpow_natCast,← zpow_add,
    show -(m:ℤ)*(k:ℤ)+(↑(k*m+j):ℤ) = (j:ℤ) by push_cast; ring,zpow_natCast]

theorem G_minus_factor {m : ℕ} (hm : Even m) (k j : ℕ) :
    (pointO m)^(2*k)-(↑(ratioU ℤ^j):O) =
      (pointO m)^(2*k)*(1-↑(ratioU ℤ^(k*m+j))) := by
  rw [mul_sub,mul_one,point_ratio_cancel hm]

theorem G_plus_factor {m : ℕ} (hm : Even m) (k j : ℕ) :
    (pointO m)^(2*k)+(↑(ratioU ℤ^j):O) =
      (pointO m)^(2*k)*(1+↑(ratioU ℤ^(k*m+j))) := by
  rw [mul_add,mul_one,point_ratio_cancel hm]

def gHit (d m : ℕ) : ℕ :=
  fibHit d (2*m+1)+fibHit d (2*m+3)+lucHit d (m+1)+lucHit d (m+2)

theorem G_strong {p d B m : ℕ} (hd : 0 < d) (hp : p ∈ newPrimes d)
    (h5 : ¬p ∣ 5) (hB : B < p) (hm : Even m) (hmB : 2*m+4 ≤ B*d) :
    StrongExponent p (rankExponent p d) (gHit d m) (evalAt m FibFrame.Packed.common.poly) := by
  have hx : StrongUnit p (pointO m) := StrongUnit.of_isUnit (evenPoint ℤ m).isUnit
  have h1 := one_sub_strong hd hp h5 hB (by omega : 2*m+1 ≤ B*d) (by omega : 0 < 2*m+1)
  have h2 := one_sub_strong hd hp h5 hB (by omega : 2*m+3 ≤ B*d) (by omega : 0 < 2*m+3)
  have h3 := one_add_strong hd hp hB (by omega : 2*(m+1) ≤ B*d) (by omega : 0 < m+1)
  have h4 := one_add_strong hd hp hB (by omega : 2*(m+2) ≤ B*d) (by omega : 0 < m+2)
  have hq : FibFrame.Packed.q = (ratioU ℤ:O) := (ratioO_val ℤ).symm
  rw [common_eval,hq,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val]
  have hg1 := (StrongExponent.of_unit (e:=rankExponent p d) (hx.pow 4)).mul h1
  have hg2 := (StrongExponent.of_unit (e:=rankExponent p d) (hx.pow 4)).mul h2
  have hg3 := (StrongExponent.of_unit (e:=rankExponent p d) (hx.pow 2)).mul h3
  have hg4 := (StrongExponent.of_unit (e:=rankExponent p d) (hx.pow 2)).mul h4
  rw [← G_minus_factor hm 2 1] at hg1
  rw [← G_minus_factor hm 2 3] at hg2
  have he3 := G_plus_factor hm 1 1
  have he4 := G_plus_factor hm 1 2
  simp only [Nat.mul_one,one_mul] at he3 he4
  rw [← he3] at hg3
  rw [← he4] at hg4
  simpa only [gHit,zero_add,one_mul,Units.val_pow_eq_pow_val,pow_one] using ((hg1.mul hg2).mul hg3).mul hg4

end FibonacciSample
