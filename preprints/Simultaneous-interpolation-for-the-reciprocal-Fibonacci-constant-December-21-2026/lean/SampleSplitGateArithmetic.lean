module

public import SampleGate

@[expose] public section

noncomputable section
namespace FibonacciSample
open Polynomial FibonacciMass FibonacciPrimary FibFrame.Gates

theorem split_eight_index {r : Row} (hMode : r.mode = .eightPos)
    (hOdd : Odd r.layer)
    {m d : ℕ} (hd : 0 < d) (hrem : 0 < remainder r m d) :
    allowed r.mode (rem r m d) ∧ Nonempty (GateIndex r d (rem r m d)) := by
  let v := rem r m d
  change allowed r.mode v ∧ Nonempty (GateIndex r d v)
  have hv : 0 < v := by
    have hh : (0:ℤ) < (v:ℤ) := by unfold v rem; rwa [Int.toNat_of_nonneg hrem.le]
    exact_mod_cast hh
  have hEq := rank_relation hrem
  change r.mode.slope*m=r.layer*d+v ∨ r.layer*d=r.mode.slope*m+v at hEq
  simp only [hMode,Mode.slope] at hEq
  refine ⟨⟨hv,by simp [hMode]⟩,?_⟩
  by_cases h : 2 ∣ v
  · have hld := (dvd_rem_iff hEq (by omega : 2 ∣ 8*m)).mp h
    have hD : Even d := even_iff_two_dvd.mpr ((Nat.prime_two.dvd_mul.mp hld).resolve_left hOdd.not_two_dvd_nat)
    obtain ⟨H,hH1,hH2,hH3⟩ := two_half_test hOdd hD hd
    exact ⟨⟨H,by simpa [hMode,split,h] using hH1,by simpa [hMode,minus,h] using And.intro hH2 hH3,
      by simp [hMode,split,h],by simp [divisor,cut,hMode,Mode.slope,split,h]⟩⟩
  · exact ⟨⟨r.layer*d,by simp [hMode,split,h],by simp [hMode,minus,h,dvd_mul_left],
      by simp [hMode,split,h],by simp [divisor,cut,hMode,Mode.slope,split,h]⟩⟩

theorem split_six_index {r : Row} (hMode : r.mode = .sixOther)
    (hL : r.layer % 4 = 2) {m : ℕ} (hm : Even m)
    {d : ℕ} (hd : 0 < d) (hrem : 0 < remainder r m d) :
    allowed r.mode (rem r m d) ∧ Nonempty (GateIndex r d (rem r m d)) := by
  let v := rem r m d
  change allowed r.mode v ∧ Nonempty (GateIndex r d v)
  have hv : 0 < v := by
    have hh : (0:ℤ) < (v:ℤ) := by unfold v rem; rwa [Int.toNat_of_nonneg hrem.le]
    exact_mod_cast hh
  have hEq := rank_relation hrem
  change r.mode.slope*m=r.layer*d+v ∨ r.layer*d=r.mode.slope*m+v at hEq
  simp only [hMode,Mode.slope] at hEq
  have hEven := hm.two_dvd
  have hv2 := (dvd_rem_iff hEq (by omega : 2 ∣ 6*m)).mpr
    (dvd_mul_of_dvd_left (by omega : 2 ∣ r.layer) d)
  refine ⟨⟨hv,by simpa [hMode] using hv2⟩,?_⟩
  obtain ⟨l,hl⟩ : ∃ l, r.layer=2*l := (show 2 ∣ r.layer by omega)
  have hOdd : Odd l := Nat.odd_iff.mpr (by omega)
  by_cases h : 4 ∣ v
  · have hld := (dvd_rem_iff hEq (by omega : 4 ∣ 6*m)).mp h
    have hld' : 2 ∣ l*d := by
      rw [hl,Nat.mul_assoc] at hld
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hld
    have hD : Even d := even_iff_two_dvd.mpr ((Nat.prime_two.dvd_mul.mp hld').resolve_left hOdd.not_two_dvd_nat)
    obtain ⟨H,hH1,hH2,hH3⟩ := two_half_test hOdd hD hd
    have h4 : 4*H=r.layer*d := by rw [hl,Nat.mul_assoc,← hH1]; omega
    exact ⟨⟨H,by simpa [hMode,split,h] using h4,by simpa [hMode,minus,h] using And.intro hH2 hH3,
      by simp [hMode,split,h],by by_cases hc : v%3=0 <;> simp [divisor,cut,split,hMode,Mode.slope,h,hc]⟩⟩
  · exact ⟨⟨l*d,by simp [hMode,split,h,hl,Nat.mul_assoc],by simp [hMode,minus,h,dvd_mul_left],
      by simpa [hMode,split,h] using hv2,by by_cases hc : v%3=0 <;> simp [divisor,cut,split,hMode,Mode.slope,h,hc]⟩⟩

theorem split_cut_index {r : Row} {m d : ℕ} (hLayer : r.mode.slope = 6 → ¬ 3 ∣ r.layer) (hd : 0 < d)
    (hrem : 0 < remainder r m d) (I : GateIndex r d (rem r m d)) :
    ∃ W : ℕ, divisor r.mode (rem r m d)*W = r.layer*d ∧
      (if cut r.mode (rem r m d) then 3 else 1)*W = I.index ∧
      (cut r.mode (rem r m d) = true → ¬ d ∣ 2*W) := by
  let v := rem r m d
  change ∃ W : ℕ, divisor r.mode v*W = r.layer*d ∧
    (if cut r.mode v then 3 else 1)*W = I.index ∧ (cut r.mode v = true → ¬ d ∣ 2*W)
  by_cases hc : cut r.mode v = true
  · have hc' := hc
    simp [cut, Bool.and_eq_true, beq_iff_eq] at hc'
    obtain ⟨hk,hv⟩ := hc'
    have h3v : 3 ∣ v := Nat.dvd_of_mod_eq_zero hv
    have he := rank_relation hrem
    change r.mode.slope*m=r.layer*d+v ∨ r.layer*d=r.mode.slope*m+v at he
    have h3ld : 3 ∣ r.layer*d := (dvd_rem_iff he (by rw [hk]; omega)).mp h3v
    have hl := hLayer hk
    have hsp : ¬3 ∣ split r.mode v := by
      cases r.mode <;> simp [split] <;> split_ifs <;> decide
    have h3H : 3 ∣ I.index :=
      (Nat.prime_three.dvd_mul.mp (I.split_mul ▸ h3ld)).resolve_left hsp
    obtain ⟨W,hW⟩ := h3H
    have hD : divisor r.mode v*W=r.layer*d := by
      rw [divisor,ite_eq_left hc,Nat.mul_assoc,← hW]
      exact I.split_mul
    refine ⟨W,hD,by simpa [hc] using hW.symm,fun _ hh => ?_⟩
    obtain ⟨u,hu⟩ := hh
    have hz : (2*r.layer)*d=(divisor r.mode v*u)*d := by
      calc
        _ = 2*(r.layer*d) := by ring
        _ = divisor r.mode v*(2*W) := by rw [← hD]; ring
        _ = _ := by rw [hu]; ring
    have hz' := Nat.eq_of_mul_eq_mul_right hd hz
    have h3 : 3 ∣ divisor r.mode v := by simp [divisor,hc]
    have hbad : 3 ∣ 2*r.layer := hz' ▸ dvd_mul_of_dvd_left h3 u
    exact hl ((Nat.prime_three.dvd_mul.mp hbad).resolve_left (by decide))
  · exact ⟨I.index,by simpa [divisor,hc] using I.split_mul,by simp [hc],fun hh => (hc hh).elim⟩
private theorem cubic_cancel {R : Type*} [CommRing R] (z x u : R) (h : x*u=z)
    (hu : u^3=1) (hu' : IsUnit (1-u)) (huU : IsUnit u) : x^2+z*x+z^2=0 := by
  have ha : (1-u)*(1+u+u^2)=0 := by linear_combination -hu
  have hb := hu'.mul_right_eq_zero.mp ha
  apply (huU.pow 2).mul_right_eq_zero.mp
  rw [← h]
  linear_combination x^2*u^2*hb
theorem split_gate_zero {r : Row} {m d p e : ℕ} (hm : Even m)
    (hd : 0 < d) (hrem : 0 < remainder r m d)
    (hv : allowed r.mode (rem r m d)) (I : GateIndex r d (rem r m d))
    (hLayer : r.mode.slope = 6 → ¬ 3 ∣ r.layer)
    (hp : p ∈ newPrimes d) (h2 : ¬p ∣ 2) (h5 : ¬p ∣ 5)
    (he0 : 0 < e) (he : e ≤ (Nat.fib d).factorization p) :
    (poly r.mode (rem r m d)).eval₂ (reduce p e) (evenPoint (ZMod (p^e)) m) = 0 := by
  let v := rem r m d
  obtain ⟨W,hW,hI,hcut⟩ := split_cut_index hLayer hd hrem I
  let D := divisor r.mode v
  let a := step r.mode v
  let Q := ratioU (ZMod (p^e))
  let U : (ModGolden p e)ˣ := if minus r.mode v then -(Q^W) else Q^W
  let x := evenPoint (ZMod (p^e)) m
  let s : ℤ := if r.mode.positive then -1 else 1
  have hDm : D ∣ v := divisor_dvd hv
  have hda : a*D=2*r.mode.slope := (steps r.mode v).2.1
  have hD : 0 < D := by
    by_contra! h
    have hz : D = 0 := by omega
    rw [hz,mul_zero] at hda
    have hh := slope_pos r
    exact hh.ne' (by exact_mod_cast (show r.mode.slope = 0 by omega))
  have hnat : D*(a*(m/2)) = r.mode.slope*m := calc
    _ = (a*D)*(m/2) := by ring
    _ = r.mode.slope*(2*(m/2)) := by rw [hda]; ring
    _ = _ := by rw [Nat.mul_div_cancel' hm.two_dvd]
  have hW' : (D:ℤ)*(W:ℤ) = (r.layer:ℤ)*(d:ℤ) := by exact_mod_cast hW
  have hnat' : (D:ℤ)*((a:ℤ)*((m/2:ℕ):ℤ)) = (r.mode.slope:ℤ)*(m:ℤ) := by
    exact_mod_cast hnat
  have hV : (D:ℤ)*((v/D:ℕ):ℤ) = (v:ℤ) := by exact_mod_cast Nat.mul_div_cancel' hDm
  have hpow : -(a:ℤ)*((m/2:ℕ):ℤ)+(W:ℤ) = s*((v/D:ℕ):ℤ) := by
    apply Int.eq_of_mul_eq_mul_left (show (D:ℤ) ≠ 0 by exact_mod_cast hD.ne')
    have h1 := hnat'
    have h2 := hW'
    cases hp' : r.mode.positive
    · have hh := remainder_eq_of_neg hp' hrem
      change r.layer*d=r.mode.slope*m+v at hh
      have hh' : (r.layer:ℤ)*(d:ℤ) = (r.mode.slope:ℤ)*(m:ℤ)+(v:ℤ) := by exact_mod_cast hh
      simp only [s,hp',Bool.false_eq_true,ite_false]
      linear_combination -h1 + h2 - hV + hh'
    · have hh := remainder_eq_of_pos hp' hrem
      change r.mode.slope*m=r.layer*d+v at hh
      have hh' : (r.mode.slope:ℤ)*(m:ℤ) = (r.layer:ℤ)*(d:ℤ)+(v:ℤ) := by exact_mod_cast hh
      simp only [s,hp',ite_true]
      linear_combination -h1 + h2 + hV - hh'
  have hxpow : x^a = Q^(-(a:ℤ)*((m/2:ℕ):ℤ)) := by
    unfold x evenPoint Q
    rw [← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_mul, neg_mul]
    congr 1
    ring
  have hcoeff : (x:ModGolden p e)^a*(U:ModGolden p e) = reduce p e (coeff r.mode v) := by
    have hu : reduce p e (rootUnit r.mode) = (↑(Q^s):ModGolden p e) := reduce_rootUnit _ _ _
    have hh : x^a*Q^W = (Q^s)^(v/D) := by
      rw [hxpow,← zpow_natCast Q W,← zpow_add,hpow,zpow_mul,zpow_natCast]
    have hr := congrArg (fun u : (ModGolden p e)ˣ => (u : ModGolden p e)) hh
    simp only [Units.val_mul,Units.val_pow_eq_pow_val] at hr
    unfold coeff signed
    cases he' : minus r.mode v
    · simpa only [U,he',Bool.false_eq_true,ite_false,map_pow,hu,Units.val_pow_eq_pow_val] using hr
    · simpa only [U,he',ite_true,map_neg,map_pow,hu,Units.val_neg,mul_neg,Units.val_pow_eq_pow_val]
        using congrArg Neg.neg hr
  have hsign := I.sign_test
  change (if minus r.mode v then d ∣ 2*I.index ∧ ¬d ∣ I.index else d ∣ I.index) at hsign
  change (if cut r.mode v then 3 else 1)*W = I.index at hI
  change cut r.mode v = true → ¬d ∣ 2*W at hcut
  rw [← hI] at hsign
  rw [eval_poly]
  change (if cut r.mode v then (x:ModGolden p e)^(2*a)+
    reduce p e (coeff r.mode v)*(x:ModGolden p e)^a+(reduce p e (coeff r.mode v))^2
    else (x:ModGolden p e)^a-reduce p e (coeff r.mode v)) = 0
  by_cases hc : cut r.mode v = true
  · rw [ite_eq_left hc,Nat.mul_comm 2 a,pow_mul]
    have hu : (U:ModGolden p e)^3=1 := by
      rw [ite_eq_left hc] at hsign
      have he' : (Q:ModGolden p e)^(3*W)=((Q:ModGolden p e)^W)^3 := by
        rw [Nat.mul_comm 3 W,pow_mul]
      cases hminus : minus r.mode v
      · have hq := sub_eq_zero.mp ((qpow_zero_test hd hp h5 he0 he (j:=3*W)).mpr
          (by simpa [hminus] using hsign))
        rw [Units.val_pow_eq_pow_val,he'] at hq
        simpa [U,hminus,Units.val_pow_eq_pow_val] using hq.symm
      · have hq := (qpow_plus_zero_test (j:=3*W) hd hp h2 h5 he0 he).mpr
          (by simpa [hminus] using hsign)
        rw [Units.val_pow_eq_pow_val,he'] at hq
        simp only [U,hminus,ite_true,Units.val_neg,Units.val_pow_eq_pow_val]
        linear_combination -hq
    have ht : IsUnit ((1:ModGolden p e)-(U:ModGolden p e)) := by
      have his := hcut hc
      cases hminus : minus r.mode v
      · have hh : ¬d ∣ W := fun hh => his (dvd_mul_of_dvd_right hh 2)
        simpa [U,hminus] using unit_one_sub_qpow (e:=e) hd hp h5 hh
      · simpa [U,hminus,sub_neg_eq_add] using
          unit_one_add_qpow hd hp h2 h5 he0 he (Or.inr his)
    exact cubic_cancel _ _ _ hcoeff hu ht U.isUnit
  · rw [ite_eq_right hc]
    rw [ite_eq_right hc,one_mul] at hsign
    have hu : (U:ModGolden p e)=1 := by
      cases hminus : minus r.mode v
      · have hq := sub_eq_zero.mp ((qpow_zero_test (j:=W) hd hp h5 he0 he).mpr
          (by simpa [hminus] using hsign))
        simpa [U,hminus] using hq.symm
      · have hq := (qpow_plus_zero_test (j:=W) hd hp h2 h5 he0 he).mpr
          (by simpa [hminus] using hsign)
        simp only [U,hminus,ite_true,Units.val_neg]
        linear_combination -hq
    rw [hu,mul_one] at hcoeff
    exact sub_eq_zero.mpr hcoeff

end FibonacciSample
