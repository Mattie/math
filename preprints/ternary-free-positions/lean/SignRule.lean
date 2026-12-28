module

public import BalancedColumns

@[expose] public section

/-! Clean translates of all even ternary shifts of a fixed coefficient. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Paired.Balanced
open Erdos406Runs.Witness

def SignRule (n : ℕ) (q : ℤ) : Prop :=
  ∀ i < n, ∀ j < n, i % 2 = j % 2 → sdigit q i * sdigit q j ≠ -1

def Pure (n : ℕ) (q : ℤ) : Prop :=
  ∃ h : ℤ, ∀ j : ℕ, CleanTo n (h + 3^(2*j)*q)

private theorem sdigit_add_pow (x k : ℤ) {n i : ℕ} (hi : i < n) :
    sdigit (x + 3^n*k) i = sdigit x i := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    cases i with
    | zero => exact low_add _ _
    | succ i =>
      rw [sdigit, tail, next_add]
      exact ih (next x) (by omega)

theorem sdigit_equiv {x y : ℤ} {n i : ℕ}
    (h : x ≡ y [ZMOD (3:ℤ)^n]) (hi : i < n) : sdigit x i = sdigit y i := by
  obtain ⟨k, hk⟩ := h.dvd
  rw [show y = x + 3^n*k by omega, sdigit_add_pow _ _ hi]

private theorem clean_congr {n : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD (3:ℤ)^n]) : CleanTo n x ↔ CleanTo n y := by
  unfold CleanTo
  rw [show x % (3:ℤ)^n = y % (3:ℤ)^n from h]

private theorem pack_add (n : ℕ) (e f : ℕ → ℤ) :
    pack n (fun i => e i + f i) = pack n e + pack n f := by
  induction n generalizing e f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, pack, ih (fun i => e (i+1)) (fun i => f (i+1))]
    ring

theorem pure_iff {n : ℕ} {q : ℤ} : Pure n q ↔ SignRule n q := by
  constructor
  · rintro ⟨h, hh⟩
    have hbase : CleanTo n h := by
      have hm : h ≡ h + (3:ℤ)^(2*n)*q [ZMOD (3:ℤ)^n] := by
        apply Int.modEq_of_dvd
        refine ⟨3^n*q, ?_⟩
        rw [two_mul, pow_add]
        ring
      exact (clean_congr hm).mpr (hh n)
    intro i hi j hj hp
    let k := max i j
    have hk : k < n := by dsimp [k]; omega
    have ik : i ≤ k := le_max_left _ _
    have jk : j ≤ k := le_max_right _ _
    have kp : k % 2 = i % 2 := by dsimp [k]; omega
    let a := (k-i)/2
    let b := (k-j)/2
    have ha : 2*a+i = k := by dsimp [a]; omega
    have hb : 2*b+j = k := by dsimp [b]; omega
    have hshift (d t : ℕ) (he : 2*d+t = k) :
        sdigit q t = bit (h+3^(2*d)*q) k - bit h k := by
      have hd := sdigit_sub ((tidy_clean ..).mpr hbase) ((tidy_clean ..).mpr (hh d)) hk
      rw [add_sub_cancel_left, sdigit_shift, ite_eq_left (show 2*d ≤ k by omega),
        show k-2*d = t by omega] at hd
      exact hd
    rw [hshift a i ha, hshift b j hb]
    have hn₀ : 0 ≤ bit h k := Int.emod_nonneg _ (by decide)
    have hn₁ := hbase.bit_le k hk
    by_cases hz : bit h k = 0
    · have ha₀ : 0 ≤ bit (h+3^(2*a)*q) k := Int.emod_nonneg _ (by decide)
      have hb₀ : 0 ≤ bit (h+3^(2*b)*q) k := Int.emod_nonneg _ (by decide)
      rw [hz, sub_zero, sub_zero]
      have hmul := mul_nonneg ha₀ hb₀
      omega
    · have ha₁ := (hh a).bit_le k hk
      have hb₁ := (hh b).bit_le k hk
      have hmul := mul_nonneg_of_nonpos_of_nonpos
        (show bit (h+3^(2*a)*q) k - bit h k ≤ 0 by omega)
        (show bit (h+3^(2*b)*q) k - bit h k ≤ 0 by omega)
      omega
  · classical
    intro hs
    let negBefore (k : ℕ) : Prop :=
      ∃ i ≤ k, i % 2 = k % 2 ∧ sdigit q i = -1
    let r (k : ℕ) : ℤ := if negBefore k then 1 else 0
    refine ⟨pack n r, fun j => ?_⟩
    let z : ℤ := 3^(2*j)*q
    have hallowed (k : ℕ) (hk : k<n) : 0 ≤ r k + sdigit z k ∧ r k + sdigit z k ≤ 1 := by
      have hr : 0 ≤ r k ∧ r k ≤ 1 := by dsimp [r]; split <;> omega
      rw [show z = 3^(2*j)*q by rfl, sdigit_shift]
      by_cases hj : 2*j ≤ k
      · rw [ite_eq_left hj]
        let i := k-2*j
        have hpar : i%2 = k%2 := by dsimp [i]; omega
        have hil : i ≤ k := by dsimp [i]; omega
        have hi : i < n := by omega
        have hsd : -1 ≤ sdigit q i ∧ sdigit q i ≤ 1 := low_bounds _
        change 0 ≤ r k + sdigit q i ∧ r k + sdigit q i ≤ 1
        by_cases hneg : negBefore k
        · simp only [r, ite_eq_left hneg]
          obtain ⟨t, htk, htp, hts⟩ := hneg
          have hsign := hs i hi t (by omega) (hpar.trans htp.symm)
          rw [hts, mul_neg_one] at hsign
          omega
        · have hne : sdigit q i ≠ -1 := fun h => hneg ⟨i, hil, hpar, h⟩
          simp only [r, ite_eq_right hneg]
          omega
      · simpa only [ite_eq_right hj, add_zero] using hr
    have hc := (tidy_clean ..).mp (pack_tidy hallowed)
    rw [pack_add] at hc
    exact (clean_congr ((Int.ModEq.refl (pack n r)).add (pack_sdigit_modEq z n))).mp hc

end Erdos406Runs.Intervals.Paired.Balanced
