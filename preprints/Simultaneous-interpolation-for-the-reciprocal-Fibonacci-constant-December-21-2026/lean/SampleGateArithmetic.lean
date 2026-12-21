module

public import SampleEndpoint
public import SampleUnitTests
public import Gates

@[expose] public section

noncomputable section
namespace FibonacciSample
open FibonacciMass FibonacciPrimary FibFrame.Gates

def rem (r : Row) (m d : ℕ) : ℕ := (remainder r m d).toNat

theorem remainder_eq_of_pos {r : Row} {m d : ℕ}
    (hs : r.mode.positive = true) (h : 0 < remainder r m d) :
    r.mode.slope*m = r.layer*d+rem r m d := by
  have he : ((rem r m d:ℕ):ℤ) = remainder r m d := Int.toNat_of_nonneg h.le
  unfold remainder orientation at he
  rw [ite_eq_left hs] at he
  exact_mod_cast (show (r.mode.slope:ℤ)*(m:ℤ) = (r.layer:ℤ)*(d:ℤ)+(rem r m d:ℤ) by omega)

theorem remainder_eq_of_neg {r : Row} {m d : ℕ}
    (hs : r.mode.positive = false) (h : 0 < remainder r m d) :
    r.layer*d = r.mode.slope*m+rem r m d := by
  have he : ((rem r m d:ℕ):ℤ) = remainder r m d := Int.toNat_of_nonneg h.le
  unfold remainder orientation at he
  rw [ite_eq_right (by simp [hs])] at he
  exact_mod_cast (show (r.layer:ℤ)*(d:ℤ) = (r.mode.slope:ℤ)*(m:ℤ)+(rem r m d:ℤ) by omega)

/-- The division by a common modulus in a rank equation is legal because
that modulus divides the other side. -/
theorem dvd_rem_iff {k m l d r b : ℕ} (h : k*m=l*d+r ∨ l*d=k*m+r) (hb : b ∣ k*m) :
    b ∣ r ↔ b ∣ l*d := by
  rcases h with h|h
  · rw [h] at hb
    exact ⟨fun hr => (Nat.dvd_add_iff_left hr).mpr hb,
      fun hl => (Nat.dvd_add_iff_right hl).mpr hb⟩
  · rw [h]
    exact Nat.dvd_add_iff_right hb

theorem two_half_test {l d : ℕ} (hl : Odd l) (hd : Even d) (hd0 : 0 < d) :
    ∃ H : ℕ, 2*H=l*d ∧ d ∣ 2*H ∧ ¬ d ∣ H := by
  obtain ⟨t,ht⟩ := hd.two_dvd
  have ht0 : 0 < t := by
    by_contra! hh
    have : t = 0 := by omega
    simp [ht,this] at hd0
  refine ⟨l*t, ?_, ?_, ?_⟩
  · rw [ht]; ring
  · exact ⟨l,by rw [ht]; ring⟩
  · rintro ⟨u,hu⟩
    have he : l*t=(2*u)*t := by rw [hu,ht]; ring
    have he' := Nat.eq_of_mul_eq_mul_right ht0 he
    exact hl.not_two_dvd_nat ⟨u,he'⟩

structure GateIndex (r : Row) (d v : ℕ) where
  index : ℕ
  split_mul : split r.mode v * index = r.layer*d
  sign_test : if minus r.mode v then (d ∣ 2*index ∧ ¬d ∣ index) else d ∣ index
  split_dvd : split r.mode v ∣ v
  denom_dvd : divisor r.mode v ∣ 2*r.mode.slope

theorem rank_relation {r : Row} {m d : ℕ} (h : 0 < remainder r m d) :
    r.mode.slope*m=r.layer*d+rem r m d ∨
      r.layer*d=r.mode.slope*m+rem r m d := by
  cases he : r.mode.positive
  · exact Or.inr (remainder_eq_of_neg he h)
  · exact Or.inl (remainder_eq_of_pos he h)

theorem gate_index_of_modes {r : Row} (hr : r.Valid) {m d : ℕ} (hm : Even m) (hd : 0 < d)
    (h2 : accepted r d) (hrem : 0 < remainder r m d) :
    allowed r.mode (rem r m d) ∧ Nonempty (GateIndex r d (rem r m d)) := by
  let v := rem r m d
  change allowed r.mode v ∧ Nonempty (GateIndex r d v)
  have hv : 0 < v := by
    have hh : (0:ℤ) < (v:ℤ) := by unfold v rem; rwa [Int.toNat_of_nonneg hrem.le]
    exact_mod_cast hh
  have hEq := rank_relation hrem
  change r.mode.slope*m=r.layer*d+v ∨ r.layer*d=r.mode.slope*m+v at hEq
  have hL := hr.1
  have hEven := hm.two_dvd
  cases hMode : r.mode
  all_goals
    simp only [hMode,Mode.layerOK] at hL
    simp only [hMode,Mode.slope] at hEq
  case eightPos =>
    have hOdd : Odd r.layer := Nat.odd_iff.mpr (by omega)
    refine ⟨⟨hv,by simp⟩,?_⟩
    by_cases h : 2 ∣ v
    · have hld := (dvd_rem_iff hEq (by omega : 2 ∣ 8*m)).mp h
      have hD : Even d := even_iff_two_dvd.mpr ((Nat.prime_two.dvd_mul.mp hld).resolve_left hOdd.not_two_dvd_nat)
      obtain ⟨H,hH1,hH2,hH3⟩ := two_half_test hOdd hD hd
      exact ⟨⟨H,by simpa [hMode,split,h] using hH1,by simpa [hMode,minus,h] using And.intro hH2 hH3,
        by simp [hMode,split,h],by simp [divisor,cut,hMode,Mode.slope,split,h]⟩⟩
    · exact ⟨⟨r.layer*d,by simp [hMode,split,h],by simp [hMode,minus,h,dvd_mul_left],
        by simp [hMode,split,h],by simp [divisor,cut,hMode,Mode.slope,split,h]⟩⟩
  case sixPos =>
    have hOdd : Odd r.layer := Nat.odd_iff.mpr (by omega)
    refine ⟨⟨hv,by simp⟩,?_⟩
    by_cases h : 2 ∣ v
    · have hld := (dvd_rem_iff hEq (by omega : 2 ∣ 6*m)).mp h
      have hD : Even d := even_iff_two_dvd.mpr ((Nat.prime_two.dvd_mul.mp hld).resolve_left hOdd.not_two_dvd_nat)
      obtain ⟨H,hH1,hH2,hH3⟩ := two_half_test hOdd hD hd
      exact ⟨⟨H,by simpa [hMode,split,h] using hH1,by simpa [hMode,minus,h] using And.intro hH2 hH3,
        by simp [hMode,split,h],by by_cases hc : v%3=0 <;> simp [divisor,cut,split,hMode,Mode.slope,h,hc]⟩⟩
    · exact ⟨⟨r.layer*d,by simp [hMode,split,h],by simp [hMode,minus,h,dvd_mul_left],
        by simp [hMode,split,h],by by_cases hc : v%3=0 <;> simp [divisor,cut,split,hMode,Mode.slope,h,hc]⟩⟩
  case eightNeg =>
    have hv2 := (dvd_rem_iff hEq (by omega : 2 ∣ 8*m)).mpr
      (dvd_mul_of_dvd_left (by omega : 2 ∣ r.layer) d)
    refine ⟨⟨hv,by simpa [hMode] using hv2⟩,?_⟩
    obtain ⟨l,hl⟩ : ∃ l, r.layer=2*l := (show 2 ∣ r.layer by omega)
    have hOdd : Odd l := Nat.odd_iff.mpr (by omega)
    by_cases h : 4 ∣ v
    · have hld := (dvd_rem_iff hEq (by omega : 4 ∣ 8*m)).mp h
      have hld' : 2 ∣ l*d := by
        rw [hl,Nat.mul_assoc] at hld
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hld
      have hD : Even d := even_iff_two_dvd.mpr ((Nat.prime_two.dvd_mul.mp hld').resolve_left hOdd.not_two_dvd_nat)
      obtain ⟨H,hH1,hH2,hH3⟩ := two_half_test hOdd hD hd
      have h4 : 4*H=r.layer*d := by rw [hl,Nat.mul_assoc,← hH1]; omega
      exact ⟨⟨H,by simpa [hMode,split,h] using h4,by simpa [hMode,minus,h] using And.intro hH2 hH3,
        by simp [hMode,split,h],by simp [divisor,cut,split,hMode,Mode.slope,h]⟩⟩
    · exact ⟨⟨l*d,by simp [hMode,split,h,hl,Nat.mul_assoc],by simp [hMode,minus,h,dvd_mul_left],
        by simpa [hMode,split,h] using hv2,by simp [divisor,cut,split,hMode,Mode.slope,h]⟩⟩
  case sixOther =>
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
  case sixNeg =>
    obtain ⟨l,hl⟩ : ∃ l, r.layer=4*l := (show 4 ∣ r.layer by omega)
    have hv4 := (dvd_rem_iff hEq (by omega : 4 ∣ 6*m)).mpr
      (dvd_mul_of_dvd_left (by omega : 4 ∣ r.layer) d)
    exact ⟨⟨hv,by simpa [hMode] using hv4⟩,⟨⟨l*d,
      by simp [hMode,split,hl,Nat.mul_assoc],by simp [hMode,minus,dvd_mul_left],
      by simpa [hMode,split] using hv4,by by_cases hc : v%3=0 <;> simp [divisor,cut,split,hMode,Mode.slope,hc]⟩⟩⟩
  case onePos =>
    exact ⟨⟨hv,by simp⟩,⟨⟨r.layer*d,by simp [hMode,split],by simp [hMode,minus,dvd_mul_left],
      by simp [hMode,split],by simp [divisor,cut,split,hMode,Mode.slope]⟩⟩⟩
  case oneNeg =>
    exact ⟨⟨hv,by simp⟩,⟨⟨r.layer*d,by simp [hMode,split],by simp [hMode,minus,dvd_mul_left],
      by simp [hMode,split],by simp [divisor,cut,split,hMode,Mode.slope]⟩⟩⟩
  case twoPos =>
    have hOdd : Odd r.layer := Nat.odd_iff.mpr (by omega)
    have hD4 : d % 4 = 2 := by simpa [accepted,hMode] using h2
    have hD : Even d := Nat.even_iff.mpr (by omega)
    have hl4 : (r.layer*d)%4=2 := by
      rw [Nat.mul_mod,hD4]
      omega
    have hv4 : v%4=2 := by omega
    obtain ⟨H,hH1,hH2,hH3⟩ := two_half_test hOdd hD hd
    exact ⟨⟨hv,by simpa [hMode] using hv4⟩,⟨⟨H,by simpa [hMode,split] using hH1,
      by simpa [hMode,minus] using And.intro hH2 hH3,by simp [hMode,split]; omega,
      by simp [divisor,cut,split,hMode,Mode.slope]⟩⟩⟩

end FibonacciSample
