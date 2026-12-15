module

public import Upper
public import NaturalWitness
public import Orbit

@[expose] public section

/-!
# Attainment of the two sharp bounds

The split witnesses use natural frequencies and natural divided-power
multipliers. Unrestricted attainment needs only constant multipliers.
-/

open Finset IsUltrametricDist

namespace Expo

open Winner Ball

noncomputable section
variable {p n b m : ℕ} {ρ : ℝ}
  {K : Type*} [NontriviallyNormedField K]

namespace Lower

theorem by_digits {A : ℕ → K} (hr : 0 < ρ) (hr1 : ρ < 1)
    (hu : ‖A m‖ = 1) (hi : ∀ j, ‖A j‖ ≤ 1)
    (hl : ∀ j, (Nat.digits p j).sum < (Nat.digits p m).sum ∨
       (Nat.digits p j).sum = (Nat.digits p m).sum ∧ j < m →
       ‖A j‖ < ρ ^ (Nat.digits p m).sum) : Wins p ρ A m := by
  have eq : weight p ρ A m = ρ ^ (Nat.digits p m).sum := by
    rw [weight, hu, mul_one]
  have small (j : ℕ) (h : ‖A j‖ < ρ ^ (Nat.digits p m).sum) :
      weight p ρ A j < weight p ρ A m := by
    rw [eq,weight]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr1.le)).trans_lt h
  have large (j : ℕ) (h : (Nat.digits p m).sum < (Nat.digits p j).sum) :
      weight p ρ A j < weight p ρ A m := by
    rw [eq,weight]
    exact (mul_le_of_le_one_right (pow_pos hr _).le (hi j)).trans_lt
      ((pow_lt_pow_iff_right_of_lt_one₀ hr hr1).mpr h)
  refine ⟨norm_pos_iff.mp (by rw [hu]; exact zero_lt_one), ?_, ?_⟩
  · intro j hj
    rcases lt_trichotomy (Nat.digits p j).sum (Nat.digits p m).sum with h|h|h
    · exact small j (hl j (.inl h))
    · exact small j (hl j (.inr ⟨h,hj⟩))
    · exact large j h
  · intro j
    rcases lt_trichotomy (Nat.digits p j).sum (Nat.digits p m).sum with h|h|h
    · exact (small j (hl j (.inl h))).le
    · rw [eq,weight,h]
      exact mul_le_of_le_one_right (pow_pos hr _).le (hi j)
    · exact (large j h).le

theorem small_digit (hp : p.Prime) (j : ℕ) (hj : (Nat.digits p j).sum ≤ 1) :
    j = 0 ∨ ∃ i, j = p ^ i := by
  have hs := Capacity.sum_blocks hp.two_le j
  rw [← Capacity.length_blocks] at hj
  cases hh : Capacity.blocks p j with
  | nil =>
    left
    simpa [hh] using hs.symm
  | cons i l =>
    right
    have h : l = [] := List.length_eq_zero_iff.mp (by simpa [hh] using hj)
    exact ⟨i, by simpa [hh,h] using hs.symm⟩

variable [IsUltrametricDist K] [IsAlgClosed K] [CompleteSpace K] [CharZero K]

theorem split (hp : p.Prime) (hn : n ≤ p) (hb : 1 ≤ b)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖)
    (hlo : Triangle.T (b + 1) ≤ n) (hhi : n < Triangle.T (b + 2))
    {allowed : K → Prop} (hnat : ∀ i : ℕ, allowed (i : K)) :
    b * p + Triangle.bonus n b ∈ counts K ρ n allowed := by
  let m := b * p + Triangle.bonus n b
  obtain ⟨U,d,w,hd,hnd,hdiv⟩ := NaturalWitness.witness hp hb hn hlo hhi
  have hsm : (Nat.digits p m).sum < p - 1 := by
    have h := Triangle.digit_sum_le hb hlo hhi
    unfold m
    rw [SplitDigits.sum_two hp (by omega) (by omega)]
    omega
  let A (j : ℕ) : K := NaturalWitness.row U d w j
  have hw : Wins p ρ A m := by
    apply by_digits hr hr1 _ (fun j => norm_natCast_le_one K _) _
    · exact le_antisymm (norm_natCast_le_one K _) (not_lt.mp fun h =>
        hnd ((Factorial.norm_nat_lt_one_iff hp hr hr1 hrad _).mp h))
    · intro j hj
      obtain ⟨v,hv⟩ := hdiv j hj
      rw [hv, Nat.cast_mul, norm_mul, ← hrad]
      exact (mul_le_of_le_one_right (pow_pos hr _).le (norm_natCast_le_one K v)).trans_lt
        ((pow_lt_pow_iff_right_of_lt_one₀ hr hr1).mpr hsm)
  refine ⟨U,d,fun i => (i : K),fun h i => (w h i : K),hd,
    fun i _ => ⟨norm_natCast_le_one K i, hnat i⟩, ?_⟩
  rw [show Moments.hasseRow U d (fun i => (i : K)) (fun h i => (w h i : K)) = A from
    funext fun j => (NaturalWitness.cast_row K U d w j).symm]
  exact ⟨⟨m,hw.1⟩,(hw.count hp hr hr1 hrad).1⟩

theorem unrestricted (hp : p.Prime) (hn : 2 ≤ n)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖) :
    p ^ (n - 2) ∈ counts K ρ n (fun _ => True) := by
  let ℓ := n - 2
  let U := range (ℓ+2)
  obtain ⟨u,w,_,h0,hz,hu⟩ := Orbit.exists_separated_moments (K := K) hp.one_lt ℓ
  let A (j : ℕ) : integers K := ∑ i ∈ U, u i ^ j * w i
  have hw : Wins p ρ (fun j => (A j : K)) (p ^ ℓ) := by
    refine by_digits hr hr1 hu (fun j => (A j).property) ?_
    have h1 : (Nat.digits p (p ^ ℓ)).sum = 1 := by
      rw [← Capacity.length_blocks, Capacity.blocks_pow hp.two_le]
      rfl
    intro j hj
    rw [h1] at hj
    have ha : A j = 0 := by
      rcases small_digit hp j (by omega) with h|⟨i,h⟩
      · subst j
        exact h0
      · subst j
        have hi : (Nat.digits p (p ^ i)).sum = 1 := by
          rw [← Capacity.length_blocks, Capacity.blocks_pow hp.two_le]
          rfl
        have ht : p ^ i < p ^ ℓ := by omega
        exact hz i ((Nat.pow_lt_pow_iff_right hp.one_lt).mp ht)
    rw [ha,Subring.coe_zero,norm_zero]
    exact pow_pos hr _
  refine ⟨U, fun _ => 1,fun i => (u i : K),fun _ i => (w i : K),
    by simp [U,ℓ]; omega,fun i _ => ⟨(u i).property,trivial⟩, ?_⟩
  have he : Moments.hasseRow U (fun _ => 1) (fun i => (u i : K)) (fun _ i => (w i : K)) =
      fun j => (A j : K) := by
    funext j
    change _ = (integers K).subtype (∑ i ∈ U, u i ^ j * w i)
    simp [Moments.hasseRow, map_sum]
  rw [he]
  exact ⟨⟨_,hw.1⟩,(hw.count hp hr hr1 hrad).1⟩

end Lower

variable [IsUltrametricDist K] [IsAlgClosed K] [CompleteSpace K] [CharZero K]

theorem exact_split (hp : p.Prime) (hn : n ≤ p) (hb : 1 ≤ b)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖)
    (hlo : Triangle.T (b + 1) ≤ n) (hhi : n < Triangle.T (b + 2))
    {allowed : K → Prop} (ha : ∀ x, allowed x → Residues.RationalResidue p x)
    (hnat : ∀ i : ℕ, allowed (i : K)) :
    IsGreatest (counts K ρ n allowed) (b * p + Triangle.bonus n b) :=
  ⟨Lower.split hp hn hb hr hr1 hrad hlo hhi hnat,
    fun _ h => Upper.split hp hn hb hr hr1 hrad hlo hhi ha h⟩

theorem exact_unrestricted (hp : p.Prime) (hn : 2 ≤ n)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖) :
    IsGreatest (counts K ρ n (fun _ => True)) (p ^ (n - 2)) :=
  ⟨Lower.unrestricted hp hn hr hr1 hrad, fun _ h => Upper.unrestricted hp hn hr hr1 hrad h⟩

end
end Expo
