module

public import Padic
public import Mathlib.Algebra.CharP.Reduced

@[expose] public section

/-!
# Prescribed rows from a residue orbit

A geometric progression cancels the interior powers of `p`. One additional
frequency cancels the left endpoint. A polynomial multiplier at frequency
zero then cancels all derivatives of order less than `k`.
-/

namespace Expo.Envelope

open Finset Ball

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

/-- Realize a truncated sequence of moments by appending a polynomial
at the zero frequency. This also allows `k = 0`. -/
private theorem pad_rows {K : Type*} [CommRing K] (n k : ℕ) (x c A : ℕ → K)
    (hA : ∀ j, A j = ∑ i ∈ range n, x i ^ j * c i)
    (allowed : K → Prop) (h0 : allowed 0) (hx : ∀ i, allowed (x i)) :
    ∃ (U : Finset ℕ) (d : ℕ → ℕ) (y : ℕ → K) (w : ℕ → ℕ → K),
      (∑ i ∈ U, d i) ≤ k + n ∧ (∀ i ∈ U, allowed (y i)) ∧
      ∀ j, Moments.hasseRow U d y w j = if j < k then 0 else A j := by
  let d (i : ℕ) := if i = n then k else 1
  let y (i : ℕ) := if i = n then 0 else x i
  let w (h i : ℕ) := if i = n then -A h else c i
  refine ⟨range (n + 1), d, y, w, ?_, ?_, ?_⟩
  · have hd : ∑ i ∈ range n, d i = ∑ _ ∈ range n, 1 :=
      sum_congr rfl fun i hi => ite_eq_right (mem_range.mp hi).ne
    rw [sum_range_succ, hd]
    simp [d, Nat.add_comm]
  · intro i _
    unfold y
    split
    · exact h0
    · exact hx i
  intro j
  rw [Moments.hasseRow, sum_range_succ]
  have hsum : (∑ i ∈ range n, ∑ h ∈ range (d i),
      ((j.choose h : K) * y i ^ (j - h)) • w h i) = A j := by
    rw [hA]
    refine sum_congr rfl fun i hi => ?_
    simp [d, y, w, (mem_range.mp hi).ne]
  rw [hsum]
  simp only [d, y, w, ite_eq_left rfl]
  rw [zero_frequency (fun h => -A h)]
  split <;> simp

/-- With an orbit of length at least `f`, the geometric moments vanish at
the prescribed interior powers and have unit norm at the right endpoint.
The extra frequency `t` cancels the left endpoint exactly. -/
theorem example_rows (p f a k : ℕ) [Fact p.Prime] (hf : 1 ≤ f)
    (E : IntermediateField ℚ_[p] ℂ_[p]) (t u : ℂ_[p])
    (ht : t ∈ E) (hlt : ‖t‖ < 1) (hu : u ∈ E) (hi : ‖u‖ ≤ 1)
    (horb : ∀ i < f - 1, ‖u ^ (p ^ (f - 1)) - u ^ (p ^ i)‖ = 1) :
    ∃ (U : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → ℂ_[p]) (w : ℕ → ℕ → ℂ_[p])
      (B : ℕ → ℂ_[p]), (∑ i ∈ U, d i) ≤ k + f + 1 ∧
      (∀ i ∈ U, ‖x i‖ ≤ 1 ∧ x i ∈ E) ∧
      (∀ j, Moments.hasseRow U d x w j =
        if j < k then 0 else t ^ (p ^ a) * B j - B (p ^ a) * t ^ j) ∧
      (∀ j, ‖B j‖ ≤ 1) ∧ (∀ i : ℕ, a < i → i < a + f → B (p ^ i) = 0) ∧
      ‖B (p ^ (a + f))‖ = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hr, hr1, hrad⟩ := PadicDisk.radius_spec p
  have hchar : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← hrad]
    exact (pow_lt_one_iff_of_nonneg hr.le (Nat.sub_pos_of_lt hp.one_lt).ne').mpr hr1
  let α : integers ℂ_[p] := ⟨u, hi⟩
  obtain ⟨v, hz, htop⟩ := shifted_weights p (a + 1) (f - 1) hchar α horb
  rw [Nat.sub_add_cancel hf] at hz htop
  rw [show a + 1 + (f - 1) = a + f by omega] at htop
  let b (j : ℕ) : integers ℂ_[p] := ∑ i ∈ range f, (α ^ i) ^ j * v i
  let B (j : ℕ) : ℂ_[p] := b j
  have hB (j : ℕ) : B j = ∑ i ∈ range f, (u ^ i) ^ j * (v i : ℂ_[p]) := by
    change (integers ℂ_[p]).subtype (∑ i ∈ range f, (α ^ i) ^ j * v i) = _
    rw [map_sum]
    exact sum_congr rfl fun _ _ => rfl
  let x (i : ℕ) := if i = f then t else u ^ i
  let c (i : ℕ) := if i = f then -B (p ^ a) else t ^ (p ^ a) * (v i : ℂ_[p])
  let A (j : ℕ) := t ^ (p ^ a) * B j - B (p ^ a) * t ^ j
  have hA (j : ℕ) : A j = ∑ i ∈ range (f + 1), x i ^ j * c i := by
    have hsum : ∑ i ∈ range f, x i ^ j * c i = t ^ (p ^ a) * B j := by
      rw [hB j, mul_sum]
      refine sum_congr rfl fun i hif => ?_
      simp only [x, c, ite_eq_right (mem_range.mp hif).ne]
      ac_rfl
    rw [sum_range_succ, hsum]
    simp [A, x, c, sub_eq_add_neg, mul_comm]
  have hx (i : ℕ) : ‖x i‖ ≤ 1 ∧ x i ∈ E := by
    unfold x
    split
    · exact ⟨hlt.le, ht⟩
    · exact ⟨by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hi, pow_mem hu i⟩
  obtain ⟨U, d, y, w, hd, hy, hw⟩ := pad_rows (f + 1) k x c A hA
    (fun z => ‖z‖ ≤ 1 ∧ z ∈ E) ⟨by simp, E.zero_mem⟩ hx
  refine ⟨U, d, y, w, B, by omega, hy, hw, fun j => (b j).property, ?_, htop⟩
  intro i hlo hhi
  have he : b (p ^ (a + 1 + (i - (a + 1)))) = 0 := hz (i - (a + 1)) (by omega)
  rw [Nat.add_sub_of_le (show a + 1 ≤ i from hlo)] at he
  exact congrArg (integers ℂ_[p]).subtype he

end
end Expo.Envelope
