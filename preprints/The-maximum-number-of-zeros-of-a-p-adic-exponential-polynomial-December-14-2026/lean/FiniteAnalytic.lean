module

public import Upper

@[expose] public section

/-!
# A fixed-field bound for all orders

The reduction assumption says that u divides x^q - x in the valuation
ring at each allowed frequency x. The parameter D bounds the digit sums
of the initial n indices. One can take t to be the least positive integer
with ‖u‖^t ≤ ρ^(D-1).
-/

namespace Expo

open Winner Ball Recurrence

noncomputable section
variable {p n m q f t D : ℕ} {ρ : ℝ}
  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K] [CharZero K]

theorem finite_bound (hp : p.Prime) (hn : 2 ≤ n)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖)
    (hq : q = p ^ f) (hq' : 1 < q)
    {allowed : K → Prop} (u : integers K)
    (hu : ∀ a : integers K, allowed (a : K) → u ∣ a ^ q - a)
    (hD : ∀ i < n, (Nat.digits p i).sum ≤ D)
    (ht : 1 ≤ t) (hprec : ‖(u : K)‖ ^ t ≤ ρ ^ (D - 1))
    (h : m ∈ counts K ρ n allowed) : m < q * (n + t - 1) := by
  obtain ⟨l,B,k,hl,ha,hrec,⟨i,hi,hui⟩,hw,hm,_⟩ :=
    Upper.normalized_count hp hn hr hr1 hrad h
  rcases lt_or_ge k n with hkn|hkn
  · exact (hm.trans_lt hkn).trans_le ((show n ≤ n + t - 1 by omega).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have hs : 1 ≤ (Nat.digits p k).sum := by
    by_contra! he
    have hem : Capacity.blocks p k = [] :=
      List.length_eq_zero_iff.mp (by rw [Capacity.length_blocks]; omega)
    have hzero := Capacity.sum_blocks hp.two_le k
    simp [hem] at hzero
    omega
  have hk : ¬ u ^ t ∣ functional B (Polynomial.X ^ k) := by
    rw [functional_pow]
    rintro ⟨a,ha⟩
    have hlt := hw.2.1 i (hi.trans_le hkn)
    simp only [weight,hui,mul_one,ha,Subring.coe_mul,Subring.coe_pow,norm_mul,norm_pow] at hlt
    have hle := (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) t) (le_one a)).trans hprec
    have hl' := hlt.trans_le (mul_le_mul_of_nonneg_left hle (pow_pos hr _).le)
    rw [← pow_add] at hl'
    have := (pow_lt_pow_iff_right_of_lt_one₀ hr hr1).mp hl'
    have := hD i hi
    omega
  obtain ⟨π,hπ,he⟩ := Ball.scale hp hr hr1 hrad
  have hneπ : π ≠ 0 := by
    intro h
    rw [h, Subring.coe_zero, norm_zero] at hπ
    exact hr.ne hπ
  have hne : B k ≠ 0 := fun he => hw.1 (congrArg Subtype.val he)
  have hrecord := Winner.record hπ B hne hw.2.1
  have hf := FiniteBound.bound hp hneπ (dvd_of_eq he) plus_unit hq hq' l
    (fun a h => hu a (ha a h)) hrec hrecord hk
  exact (hm.trans_lt hf).trans_le (Nat.mul_le_mul_left q (by omega))

end
end Expo
