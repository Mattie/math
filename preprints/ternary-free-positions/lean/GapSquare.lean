module

public import Strip
public import BalancedColumns

@[expose] public section

/-! The square rows force the second block at a low gap. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Paired Paired.Balanced
open Erdos406Runs.FirstZeroLow (B)

private lemma divisible_of_clean_ones {d : ℕ} {Z : ℤ}
    (hZ : CleanTo d Z) (h : CleanTo d (Z+aa d)) : (3 : ℤ)^d ∣ Z := by
  have hhalf := Word.half hZ
  have hz := Int.emod_nonneg Z (pos3i d).ne'
  have ha := two d
  have hp := pos3i d
  have ha0 : 0 ≤ aa d := by omega
  have ha1 : aa d < (3 : ℤ)^d := by omega
  have hsum0 : 0 ≤ Z%(3 : ℤ)^d+aa d := by omega
  have hsum1 : Z%(3 : ℤ)^d+aa d < (3 : ℤ)^d := by omega
  have eq : (Z+aa d)%(3 : ℤ)^d = Z%(3 : ℤ)^d+aa d := by
    rw [Int.add_emod, Int.emod_eq_of_lt ha0 ha1, Int.emod_eq_of_lt hsum0 hsum1]
  have hl := Word.half h
  rw [eq] at hl
  exact Int.dvd_of_emod_eq_zero (by omega)

private lemma clean_quotient_rows {d j : ℕ} {x Z u W : ℤ}
    (hx : x = 1+3^d*u) (hZ : Z = 3^d*W) (hj : j ≤ d)
    (h : CleanTo (2*d) (Z+aa j*x^2)) :
    CleanTo d (W+((3 : ℤ)^j-1)*u) := by
  have eq : Z+aa j*x^2 = aa j+3^d*(W+((3 : ℤ)^j-1)*u)+3^(2*d)*(aa j*u^2) := by
    rw [hZ, hx, two_mul d, pow_add, ← two j]
    ring
  rw [eq] at h
  have h' := clean_congr h (Int.add_mul_emod_self_left ..)
  have hcut := cut (i := d) (l := d) h' (by omega)
  have hj0 : 0 ≤ aa j := by have := two j; have := pos3i j; omega
  have hj1 : aa j < (3 : ℤ)^d := by
    have := two j
    have := pos3i j
    have : (3 : ℤ)^j ≤ 3^d := pow_le_pow_right₀ (by decide) hj
    omega
  rwa [Int.add_mul_ediv_left _ _ (pos3i d).ne', Int.ediv_eq_zero_of_lt hj0 hj1,
    zero_add] at hcut

/-- The square rows and the first digit of `u` already force the second block. -/
theorem square_forces_of_clean_rows {d : ℕ} {x Z u : ℤ}
    (hx : x = 1+3^d*u) (hu : u%3 = 1)
    (rows : ∀ j ≤ d, CleanTo (2*d) (Z+aa j*x^2)) :
    ∃ D : ℤ, Z = (x-1)+3^(2*d)*D := by
  have hz : CleanTo d Z := by
    have h := shorten (rows 0 (Nat.zero_le d)) (by omega : d ≤ 2*d)
    simpa only [show aa 0 = 0 by rfl, zero_mul, add_zero] using h
  have hd := shorten (rows d le_rfl) (by omega : d ≤ 2*d)
  have eq : Z+aa d*x^2 = Z+aa d+3^d*(aa d*(2*u+3^d*u^2)) := by rw [hx]; ring
  rw [eq] at hd
  have hadd := clean_congr hd (Int.add_mul_emod_self_left ..)
  obtain ⟨W,hW⟩ := divisible_of_clean_ones hz hadd
  have clean (j : ℕ) (hj : j ≤ d) := clean_quotient_rows hx hW hj (rows j hj)
  have hbase : CleanTo d (W-u) := by
    have h := clean d le_rfl
    rw [show W+((3 : ℤ)^d-1)*u = W-u+3^d*u by ring] at h
    exact clean_congr h (Int.add_mul_emod_self_left ..)
  have eqmod : (0 : ℤ) ≡ W-u [ZMOD (3 : ℤ)^d] := by
    apply eq_of_bits
    intro i hi
    have hshift := clean i (by omega)
    rw [show W+((3 : ℤ)^i-1)*u = (W-u)+3^i*u by ring] at hshift
    have hine := hshift.bit_le i hi
    have hbasei := hbase.bit_le i hi
    have hnonneg : 0 ≤ bit (W-u) i := Int.emod_nonneg _ (by decide)
    have hsum : bit ((W-u)+3^i*u) i = (bit (W-u) i+1)%3 := by
      simp only [bit, Int.add_mul_ediv_left _ _ (pos3i i).ne']
      rw [Int.add_emod, hu]
    rw [hsum] at hine
    have hz : bit (W-u) i = 0 := by omega
    simpa [bit] using hz.symm
  obtain ⟨D,hD⟩ := eqmod.dvd
  refine ⟨D,?_⟩
  rw [hW, hx, two_mul d, pow_add]
  linear_combination (3 : ℤ)^d * hD

/-- The first step with the low-gap hypotheses. -/
theorem square_forces {d : ℕ} {x Z u : ℤ}
    (_hd : 1 ≤ d) (hx : x = 1+3^d*u) (hu : u%3 = 1) (_cx : CleanTo (2*d) x)
    (rows : ∀ j ≤ d, CleanTo (2*d) (Z+aa j*x^2)) :
    ∃ D : ℤ, Z = (x-1)+3^(2*d)*D :=
  square_forces_of_clean_rows hx hu rows

lemma square_expansion {d j : ℕ} {x Z u D : ℤ}
    (hx : x = 1+3^d*u) (hZ : Z = (x-1)+3^(2*d)*D) :
    Z+aa j*x^2 = aa j+3^(d+j)*u+3^(2*d)*(D+aa j*u^2) := by
  rw [hZ, hx, pow_add _ d j, two_mul d, pow_add _ d d, ← two j]
  ring

private lemma cubic_coefficient (j : ℕ) : (B j : ℤ)+2*aa j = 3^j*aa j := by
  cases j with
  | zero => decide
  | succ j =>
    have h : 2 ≤ (3 : ℕ)^(j+1) :=
      (by decide : 2 ≤ 3).trans
        (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 1 ≤ j+1))
    rw [B, Int.natCast_mul, Int.natCast_sub h, Int.natCast_pow]
    change aa (j+1)*((3 : ℤ)^(j+1)-2)+2*aa (j+1) = 3^(j+1)*aa (j+1)
    ring

lemma cubic_expansion {d j : ℕ} {x Z u D : ℤ}
    (hx : x = 1+3^d*u) (hZ : Z = (x-1)+3^(2*d)*D) :
    6*aa j*x*Z+(B j : ℤ)*x^3 =
      (B j : ℤ)+3^(d+j+1)*aa j*u+3^(2*d+1)*aa j*(3^j*u^2+2*D)+
        3^(3*d)*(6*aa j*u*D+(B j : ℤ)*u^3) := by
  rw [hZ, hx, show 3*d = d+d+d by omega, two_mul d]
  simp only [pow_add, pow_one]
  linear_combination (3*((3 : ℤ)^d*u+((3 : ℤ)^d*u)^2)) * cubic_coefficient j

lemma cubic_expansion_mod {d j n : ℕ} {x Z u D : ℤ}
    (hn : n ≤ 3*d) (hx : x = 1+3^d*u) (hZ : Z = (x-1)+3^(2*d)*D) :
    6*aa j*x*Z+(B j : ℤ)*x^3 ≡
      (B j : ℤ)+3^(d+j+1)*aa j*u+3^(2*d+1)*aa j*(3^j*u^2+2*D) [ZMOD (3 : ℤ)^n] := by
  rw [cubic_expansion hx hZ]
  apply Int.ModEq.of_dvd (n := (3 : ℤ)^(3*d)) (pow_dvd_pow _ hn)
  exact Int.add_mul_emod_self_left ..

/-- The remainder parameter is the difference of the two blocks above position `2*d`. -/
lemma delta_eq_quotient {d : ℕ} {x Z u D : ℤ}
    (hd : 1 ≤ d) (hx : x = 1+3^d*u) (hZ : Z = (x-1)+3^(2*d)*D) :
    D = Z / (3 : ℤ)^(2*d) - x / 3^(2*d) := by
  have hp : 1 < (3 : ℤ)^d := by
    exact pow_lt_pow_right₀ (a := (3 : ℤ)) (by decide) (by omega : 0 < d)
  have high (r : ℤ) (hr : 0 ≤ r) (hr' : r < (3 : ℤ)^d) :
      (r+3^d*u)/(3 : ℤ)^(2*d) = u/3^d := by
    rw [two_mul d, pow_add, ← Int.ediv_ediv_of_nonneg (pos3i d).le,
      Int.add_mul_ediv_left _ _ (pos3i d).ne', Int.ediv_eq_zero_of_lt hr hr', zero_add]
  have hx' : x/(3 : ℤ)^(2*d) = u/3^d := by rw [hx, high 1 (by decide) hp]
  have hx'' : (x-1)/(3 : ℤ)^(2*d) = u/3^d := by
    rw [hx, show 1+3^d*u-1 = 0+3^d*u by ring, high 0 le_rfl (pos3i d)]
  rw [hZ, Int.add_mul_ediv_left _ _ (pos3i (2*d)).ne', hx', hx'', add_sub_cancel_left]

lemma delta_sdigit {d m i : ℕ} {x Z u D : ℤ}
    (hd : 1 ≤ d) (hx : x = 1+3^d*u) (hZ : Z = (x-1)+3^(2*d)*D)
    (cx : CleanTo (2*d+m) x) (cZ : CleanTo (2*d+m) Z) (hi : i < m) :
    sdigit D i = bit Z (2*d+i)-bit x (2*d+i) := by
  rw [delta_eq_quotient hd hx hZ]
  have hx' := (tidy_clean ..).mpr (cut (i := 2*d) (l := m) cx le_rfl)
  have hZ' := (tidy_clean ..).mpr (cut (i := 2*d) (l := m) cZ le_rfl)
  rw [sdigit_sub hx' hZ' hi, slice_bit, slice_bit]

#print axioms square_forces
#print axioms square_expansion
#print axioms cubic_expansion
#print axioms cubic_expansion_mod
#print axioms delta_sdigit

end Erdos406Runs.Intervals.Long.Gap
