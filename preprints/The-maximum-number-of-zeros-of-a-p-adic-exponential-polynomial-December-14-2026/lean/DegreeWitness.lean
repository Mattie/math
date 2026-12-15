module

public import Padic
public import Mathlib.Algebra.CharP.Reduced

@[expose] public section

/-!
# Attainment with prescribed frequency field

A Frobenius shift places the vanishing moments of a geometric progression
at consecutive powers of `p` starting at `p ^ b`. A polynomial multiplier
at frequency zero cancels the remaining early derivatives.
-/

namespace Expo.Degree

open Finset Ball Winner

noncomputable section

/-- Shifting the starting power leaves distinct residues distinct. -/
private theorem shifted_weights {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] (p b ℓ : ℕ) [Fact p.Prime] (hchar : ‖(p : K)‖ < 1)
    (a : integers K) (horb : ∀ i < ℓ, ‖(a : K) ^ (p ^ ℓ) - (a : K) ^ (p ^ i)‖ = 1) :
    ∃ w : ℕ → integers K,
      (∀ i < ℓ, ∑ j ∈ range (ℓ + 1), (a ^ j) ^ (p ^ (b + i)) * w j = 0) ∧
      ‖((∑ j ∈ range (ℓ + 1), (a ^ j) ^ (p ^ (b + ℓ)) * w j : integers K) : K)‖ = 1 := by
  let I := cut K zero_lt_one
  let φ := Ideal.Quotient.mk I
  have : I.IsPrime := Orbit.cut_prime
  have hp0 : (p : integers K ⧸ I) = 0 := by
    rw [← map_natCast φ, Ideal.Quotient.eq_zero_iff_mem]
    change ‖(integers K).subtype (p : integers K)‖ < 1
    rwa [map_natCast]
  have : CharP (integers K ⧸ I) p := by
    rw [← CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) hp0]
    infer_instance
  have hsep (i : ℕ) (hi : i < ℓ) : (φ a) ^ (p ^ ℓ) ≠ (φ a) ^ (p ^ i) := by
    rw [← map_pow, ← map_pow, ne_eq, Ideal.Quotient.eq]
    change ¬ ‖(a : K) ^ (p ^ ℓ) - (a : K) ^ (p ^ i)‖ < 1
    rw [horb i hi]
    exact lt_irrefl _
  have hshift (i : ℕ) (hi : i < ℓ) :
      (φ (a ^ (p ^ b))) ^ (p ^ ℓ) ≠ (φ (a ^ (p ^ b))) ^ (p ^ i) := by
    rw [map_pow, pow_right_comm _ (p ^ b) (p ^ ℓ), pow_right_comm _ (p ^ b) (p ^ i)]
    exact (iterateFrobenius_inj (integers K ⧸ I) p b).ne (hsep i hi)
  obtain ⟨w, hz, hu⟩ := Moore.exists_weights φ (a ^ (p ^ b)) hshift
  have he (i : ℕ) :
      ∑ j ∈ range (ℓ + 1), (a ^ j) ^ (p ^ (b + i)) * w j =
      ∑ j ∈ range (ℓ + 1), w j * ((a ^ (p ^ b)) ^ j) ^ (p ^ i) := by
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_mul, pow_right_comm a j (p ^ b), mul_comm]
  refine ⟨w, ?_, ?_⟩
  · intro i hi
    rw [he, hz i hi]
  · rw [he]
    exact Orbit.norm_eq_one hu

/-- At frequency zero, each divided-power weight contributes to exactly
one derivative. -/
private theorem zero_frequency {R : Type*} [CommRing R] (w : ℕ → R) (k j : ℕ) :
    (∑ h ∈ range k, ((j.choose h : R) * (0 : R) ^ (j - h)) • w h) =
      if j < k then w j else 0 := by
  have he (h : ℕ) : ((j.choose h : R) * (0 : R) ^ (j - h)) • w h =
      if j = h then w h else 0 := by
    rcases lt_trichotomy j h with hlt | rfl | hgt
    · simp [hlt.ne, Nat.choose_eq_zero_of_lt hlt]
    · simp
    · simp [hgt.ne', zero_pow (Nat.sub_pos_of_lt hgt).ne']
  simp_rw [he]
  simp

/-- Add a zero frequency of multiplicity one more than the largest
power of `p` omitted by the shift. -/
private theorem shifted_witness (p b ℓ : ℕ) [Fact p.Prime] (hb : 1 ≤ b)
    (E : IntermediateField ℚ_[p] ℂ_[p]) (a : integers ℂ_[p]) (ha : (a : ℂ_[p]) ∈ E)
    (horb : ∀ i < ℓ, ‖(a : ℂ_[p]) ^ (p ^ ℓ) - (a : ℂ_[p]) ^ (p ^ i)‖ = 1) :
    p ^ (b + ℓ) ∈ counts ℂ_[p] (PadicDisk.radius p) (ℓ + 1 + (p ^ (b - 1) + 1))
      (fun x => x ∈ E) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hr, hr1, hrad⟩ := PadicDisk.radius_spec p
  have hchar : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← hrad]
    exact (pow_lt_one_iff_of_nonneg hr.le (Nat.sub_pos_of_lt hp.one_lt).ne').mpr hr1
  obtain ⟨w, hz, hu⟩ := shifted_weights p b ℓ hchar a horb
  let k := p ^ (b - 1) + 1
  let A (j : ℕ) : integers ℂ_[p] := ∑ i ∈ range (ℓ + 1), (a ^ i) ^ j * w i
  let B (j : ℕ) : ℂ_[p] := if j < k then 0 else (A j : ℂ_[p])
  have hw : Wins p (PadicDisk.radius p) B (p ^ (b + ℓ)) := by
    have hdigit (i : ℕ) : (Nat.digits p (p ^ i)).sum = 1 := by
      rw [← Capacity.length_blocks, Capacity.blocks_pow hp.two_le]
      rfl
    refine Lower.by_digits hr hr1 ?_ ?_ ?_
    · have hk : k ≤ p ^ (b + ℓ) :=
        Nat.pow_lt_pow_right hp.one_lt (show b - 1 < b + ℓ by omega)
      rw [show B (p ^ (b + ℓ)) = (A (p ^ (b + ℓ)) : ℂ_[p]) from ite_eq_right hk.not_gt]
      exact hu
    · intro j
      unfold B
      split
      · simp
      · exact (A j).property
    · intro j hj
      rw [hdigit] at hj
      have hzero : B j = 0 := by
        rcases Lower.small_digit hp j (by omega) with rfl | ⟨i, rfl⟩
        · simp [B, k]
        · rw [hdigit] at hj
          have hi : i < b + ℓ := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by omega)
          rcases lt_or_ge i b with h | h
          · have hlt : p ^ i < k := Nat.lt_succ_of_le
              (Nat.pow_le_pow_right hp.pos (show i ≤ b - 1 by omega))
            exact ite_eq_left hlt
          · have he : A (p ^ (b + (i - b))) = 0 := hz (i - b) (by omega)
            rw [Nat.add_sub_of_le h] at he
            simp [B, he]
      rw [hzero, norm_zero]
      exact pow_pos hr _
  let m (i : ℕ) := if i = ℓ + 1 then k else 1
  let x (i : ℕ) : ℂ_[p] := if i = ℓ + 1 then 0 else (a : ℂ_[p]) ^ i
  let v (h i : ℕ) : ℂ_[p] := if i = ℓ + 1 then -(A h : ℂ_[p]) else (w i : ℂ_[p])
  refine ⟨range (ℓ + 1 + 1), m, x, v, ?_, ?_, ?_⟩
  · have hm : ∑ i ∈ range (ℓ + 1), m i = ∑ _ ∈ range (ℓ + 1), 1 :=
      sum_congr rfl fun i hi => ite_eq_right (mem_range.mp hi).ne
    rw [sum_range_succ, hm]
    simp [m, k]
  · intro i _
    unfold x
    split
    · exact ⟨by simp, E.zero_mem⟩
    · exact ⟨by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (le_one a), pow_mem ha i⟩
  have he : Moments.hasseRow (range (ℓ + 1 + 1)) m x v = B := by
    funext j
    rw [Moments.hasseRow, sum_range_succ]
    have hsum : (∑ i ∈ range (ℓ + 1), ∑ h ∈ range (m i),
        ((j.choose h : ℂ_[p]) * x i ^ (j - h)) • v h i) = (A j : ℂ_[p]) := by
      change _ = (integers ℂ_[p]).subtype (∑ i ∈ range (ℓ + 1), (a ^ i) ^ j * w i)
      rw [map_sum]
      refine sum_congr rfl fun i hi => ?_
      simp [m, x, v, (mem_range.mp hi).ne]
    rw [hsum]
    simp only [m, x, v, ite_eq_left rfl]
    rw [zero_frequency (fun h => -(A h : ℂ_[p]))]
    by_cases hj : j < k <;> simp [B, hj]
  rw [he]
  exact ⟨⟨_, hw.1⟩, (hw.count hp hr hr1 hrad).1⟩

/-- A residue orbit of length at least `d` suffices for unrestricted
attainment at order `d + 2` for odd primes and `d + 3` for the prime two. -/
theorem witness (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d)
    (E : IntermediateField ℚ_[p] ℂ_[p]) (a : integers ℂ_[p]) (ha : (a : ℂ_[p]) ∈ E)
    (horb : ∀ i < d - 1, ‖(a : ℂ_[p]) ^ (p ^ (d - 1)) - (a : ℂ_[p]) ^ (p ^ i)‖ = 1) :
    p ^ (d + if p = 2 then 1 else 0) ∈ counts ℂ_[p] (PadicDisk.radius p)
      (d + (if p = 2 then 3 else 2)) (fun x => x ∈ E) := by
  by_cases he : p = 2
  · have h := shifted_witness p 2 (d - 1) (by decide) E a ha horb
    have h2 : p ^ (2 - 1) + 1 = 3 := by norm_num [he]
    rw [ite_eq_left he, ite_eq_left he]
    rwa [show 2 + (d - 1) = d + 1 by omega, Nat.sub_add_cancel hd, h2] at h
  · have h := shifted_witness p 1 (d - 1) le_rfl E a ha horb
    rw [ite_eq_right he, ite_eq_right he]
    rwa [show 1 + (d - 1) = d by omega, Nat.sub_add_cancel hd, Nat.sub_self, pow_zero] at h

end
end Expo.Degree
