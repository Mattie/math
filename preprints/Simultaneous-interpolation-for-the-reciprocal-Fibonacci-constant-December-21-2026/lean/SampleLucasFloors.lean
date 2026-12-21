module

public import SampleFloorWindow

@[expose] public section

noncomputable section
namespace FibonacciSample
open FibonacciMass MeasureScout.Clearing

theorem lucas_seven_floor {r : Row} (hm : r.mode = .twoPos)
    (hh : Odd r.layer) {d : ℕ} (hd : 0 < d) {t : ℝ}
    (hl : crossing r d-(d:ℝ)/14 ≤ t)
    (hu : t < crossing r d+(d:ℝ)/8) :
    ⌊(7:ℝ)*t/(d:ℝ)⌋ = sideFloor r 7 true ∨
      ⌊(7:ℝ)*t/(d:ℝ)⌋ = sideFloor r 7 true+1 := by
  obtain ⟨k,hk⟩ := hh
  have hdd : (0:ℝ) < d := by exact_mod_cast hd
  have hcentre : (r.center:ℝ) = (k:ℝ)+1/2 := by
    rw [cast_center,hm,Mode.slope,hk]
    push_cast
    ring
  have hf : sideFloor r 7 true = 7*(k:ℤ)+3 := by
    rw [floor_center_above,hcentre]
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have hlow : ((7*(k:ℤ)+3:ℤ):ℝ) ≤ 7*t/(d:ℝ) := by
    apply (le_div_iff₀ hdd).mpr
    rw [crossing,hcentre] at hl
    push_cast
    nlinarith
  have hhigh : 7*t/(d:ℝ) < ((7*(k:ℤ)+5:ℤ):ℝ) := by
    apply (div_lt_iff₀ hdd).mpr
    rw [crossing,hcentre] at hu
    push_cast
    nlinarith
  have hlow' := Int.le_floor.mpr hlow
  have hhigh' := Int.floor_lt.mpr hhigh
  rw [hf]
  omega

theorem lucas_seven_floor_before {r : Row} (hm : r.mode = .twoPos)
    (hh : Odd r.layer) {d : ℕ} (hd : 0 < d) {t : ℝ}
    (hl : crossing r d-(d:ℝ)/14 ≤ t) (hu : t < crossing r d) :
    ⌊(7:ℝ)*t/(d:ℝ)⌋ = sideFloor r 7 false := by
  have hdd : (0:ℝ) < d := by exact_mod_cast hd
  have hfalse : sideFloor r 7 false = sideFloor r 7 true := by
    have hk : ¬2 ∣ 7*r.layer := by
      rintro ⟨k,h⟩
      have hn := Nat.odd_iff.mp hh
      omega
    simp [sideFloor,hm,Mode.slope,hk]
  have hp := lucas_seven_floor hm hh hd hl (by linarith)
  rw [hfalse]
  rcases hp with hp | hp
  · exact hp
  · have hlt : 7*t/(d:ℝ) < 7*(r.center:ℝ) := by
      apply (div_lt_iff₀ hdd).mpr
      unfold crossing at hu
      nlinarith
    have hmono := Int.floor_mono hlt.le
    have hc : sideFloor r 7 true = ⌊(7:ℝ)*(r.center:ℝ)⌋ := by
      simpa only [Nat.cast_ofNat] using floor_center_above r 7
    rw [← hc] at hmono
    omega

theorem lucas_paid_finish {r : Row} (hm : r.mode = .twoPos)
    (hr : r.mode.layerOK r.layer) {m d : ℕ}
    (h6 : (6*m/d:ℕ) = sideFloor r 6 true)
    (h8 : (8*m/d:ℕ) = sideFloor r 8 true)
    (h7 : (7*m/d:ℕ) = sideFloor r 7 true+1) :
    ¬ paid m d := by
  have hcarry := congrArg Prod.snd (carry_table hr)
  simp only [hm] at hcarry
  unfold paid
  intro hpaid
  have hle : (7*m/d:ℕ)+(7*m/d:ℕ) ≤ (6*m/d:ℕ)+(8*m/d:ℕ) := hpaid.2
  have hle' : ((7*m/d:ℕ):ℤ)+((7*m/d:ℕ):ℤ) ≤
      ((6*m/d:ℕ):ℤ)+((8*m/d:ℕ):ℤ) := by exact_mod_cast hle
  rw [h7,h6,h8] at hle'
  unfold carry at hcarry
  omega

end FibonacciSample
