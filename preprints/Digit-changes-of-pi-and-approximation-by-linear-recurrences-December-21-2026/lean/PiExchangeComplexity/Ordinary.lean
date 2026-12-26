/- Adapted from Mick Darling, PiExchangeComplexity, ebcafabf (Apache-2.0).
Use the sharper loss bound in the final polynomial count. -/
import PiExchangeComplexity.Marking
import PiExchangeComplexity.Growth

namespace PiExchange
open Real Finset

def Ordinary (a : ℕ) (x : ℚ) : Prop :=
  2 ≤ x.den ∧ |π - (x:ℝ)| ≤ (x.den : ℝ)^(-(2+u a))

private theorem apart {x y : ℚ} (ne : x ≠ y) :
    1 ≤ |(x:ℝ)-y| * ((x.den:ℝ)*y.den) := by
  have xp : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  have yp : (0:ℝ) < y.den := by exact_mod_cast y.den_pos
  let z : ℤ := x.num*y.den - y.num*x.den
  have eq : (z:ℝ) = ((x:ℝ)-y) * ((x.den:ℝ)*y.den) := by
    unfold z
    rw [Rat.cast_def,Rat.cast_def]
    push_cast
    field_simp
  have h : z ≠ 0 := by
    have : (x:ℝ) ≠ y := by exact_mod_cast ne
    exact fun hz => (mul_ne_zero (sub_ne_zero.mpr this) (mul_pos xp yp).ne')
      (by rw [← eq,hz,Int.cast_zero])
  have lower : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |z| from Int.add_one_le_of_lt (abs_pos.mpr h))
  rw [eq,abs_mul,abs_of_pos (mul_pos xp yp)] at lower
  exact lower

private theorem pack {s : Finset ℚ} {k : ℕ} (f : ℚ → ℝ)
    (bounds : ∀ x ∈ s, 0 ≤ f x ∧ f x < k)
    (gap : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ |f x-f y|) : s.card ≤ k := by
  have mem : ∀ x ∈ s, ⌊f x⌋₊ ∈ range k := fun x h =>
    mem_range.mpr ((Nat.floor_lt (bounds x h).1).mpr (bounds x h).2)
  have inj : Set.InjOn (fun x => ⌊f x⌋₊) (s : Set ℚ) := by
    intro x hx y hy e
    by_contra h
    apply (gap x hx y hy h).not_gt
    change ⌊f x⌋₊ = ⌊f y⌋₊ at e
    have le := Nat.floor_le (bounds x hx).1
    have lt := Nat.lt_floor_add_one (f x)
    rw [e] at le lt
    rw [abs_lt]
    constructor <;> linarith [Nat.floor_le (bounds y hy).1, Nat.lt_floor_add_one (f y)]
  simpa using card_le_card_of_injOn _ mem inj

private theorem sumFibers (s : Finset ℚ) (f : ℚ → ℕ) (I : Finset ℕ) (k : ℕ)
    (mem : ∀ x ∈ s, f x ∈ I)
    (small : ∀ i ∈ I, (s.filter fun x => f x = i).card ≤ k) : s.card ≤ I.card*k := by
  have sub : s ⊆ I.biUnion fun i => s.filter fun x => f x = i :=
    fun x hx => mem_biUnion.mpr ⟨f x,mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le ..).trans
    (by simpa using sum_le_sum small))

private theorem smallBlock (a j : ℕ) (s : Finset ℚ) (ord : ∀ x ∈ s, Ordinary a x)
    (scale : ∀ x ∈ s, Nat.log 2 x.den = j) : s.card ≤ 9 := by
  let Q := (2:ℝ)^j
  have qp : 0 < Q := by unfold Q; positivity
  have den (x) (h : x ∈ s) : Q ≤ x.den ∧ (x.den:ℝ) ≤ 2*Q := by
    unfold Q
    rw [← scale x h,← pow_succ']
    exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 x.den_pos.ne',
      by exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two x.den).le⟩
  apply pack (fun x => 4+((x:ℝ)-π)*(4*Q^2))
  · intro x hx
    have hh := ord x hx
    have hem : (1:ℝ) ≤ x.den := by exact_mod_cast x.den_pos
    have hu : 0 ≤ u a := by unfold u; positivity
    have h : |(x:ℝ)-π| ≤ 1/Q^2 := by
      rw [abs_sub_comm]
      refine hh.2.trans ((Real.rpow_le_rpow_of_exponent_le hem
        (by linarith : -(2+u a) ≤ -(2:ℝ))).trans ?_)
      rw [Real.rpow_neg (by positivity),Real.rpow_two,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ qp.le (den x hx).1 _)
    have hs := (le_div_iff₀ (by positivity : 0 < Q^2)).mp h
    rw [← abs_of_pos (by positivity : 0 < Q^2),← abs_mul,abs_le] at hs
    norm_num
    constructor <;> linarith
  · intro x hx y hy ne
    have h := (apart ne).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (den x hx).2 (den y hy).2 (by positivity) (by positivity)) (abs_nonneg _))
    rw [show 4+((x:ℝ)-π)*(4*Q^2)-(4+((y:ℝ)-π)*(4*Q^2)) = ((x:ℝ)-y)*(2*Q*(2*Q)) by ring,
      abs_mul,abs_of_pos (by positivity : 0 < 2*Q*(2*Q))]
    exact h

private theorem gapLog (a : ℕ) {x y : ℚ} (ox : Ordinary a x) (oy : Ordinary a y)
    (ne : x ≠ y) (xy : x.den ≤ y.den) (large : 2^(2*H a) ≤ x.den) :
    log x.den/(2*H a) ≤ log y.den - log x.den := by
  have xp : (1:ℝ) ≤ x.den := by exact_mod_cast x.den_pos
  have yp : (1:ℝ) ≤ y.den := by exact_mod_cast y.den_pos
  have hp : (0:ℝ) < H a := by exact_mod_cast Hpos a
  have up : 0 ≤ u a := by unfold u; positivity
  have ap : |(x:ℝ)-y| ≤ 2*(x.den:ℝ)^(-(2+u a)) := by
    have h := oy.2.trans (Real.rpow_le_rpow_of_nonpos (by positivity)
      (show (x.den:ℝ) ≤ y.den by exact_mod_cast xy) (by linarith))
    linarith [abs_sub_le (x:ℝ) π y,abs_sub_comm π (x:ℝ),ox.2]
  have h := (apart ne).trans (mul_le_mul_of_nonneg_right ap
    (by positivity : 0 ≤ (x.den:ℝ)*y.den))
  have hl := log_nonneg h
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_rpow (by positivity)] at hl
  have hh := Real.log_le_log (by positivity)
    (show (2:ℝ)^(2*H a) ≤ x.den by exact_mod_cast large)
  rw [Real.log_pow] at hh
  push_cast at hh
  unfold u at hl
  field_simp at hl ⊢
  linarith

private theorem largeBlock (a j : ℕ) (s : Finset ℚ) (ord : ∀ x ∈ s, Ordinary a x)
    (large : ∀ x ∈ s, 2^(2*H a) ≤ x.den)
    (scale : ∀ x ∈ s, Nat.log 2 (Nat.log 2 x.den) = j) : s.card ≤ 4*H a := by
  let L := (2:ℝ)^j*log 2
  have lp : 0 < L := by unfold L; positivity
  have hp : (0:ℝ) < H a := by exact_mod_cast Hpos a
  have den (x) (h : x ∈ s) : L ≤ log x.den ∧ log x.den < 2*L := by
    have hx := (ord x h).1
    have le : 2^(2^j) ≤ x.den := by
      rw [← Nat.le_log_iff_pow_le Nat.one_lt_two x.den_pos.ne',← scale x h]
      exact Nat.pow_log_le_self 2 (by
        have := (Nat.le_log_iff_pow_le Nat.one_lt_two x.den_pos.ne').mpr
          (show 2^1 ≤ x.den from hx)
        omega)
    have lt : x.den < 2^(2^(j+1)) := by
      rw [← Nat.log_lt_iff_lt_pow Nat.one_lt_two x.den_pos.ne',← scale x h]
      exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
    have h1 := log_le_log (by positivity) (show (2:ℝ)^(2^j:ℕ) ≤ x.den by exact_mod_cast le)
    have h2 := log_lt_log (by positivity) (show (x.den:ℝ) < 2^(2^(j+1):ℕ) by exact_mod_cast lt)
    rw [Real.log_pow] at h1 h2
    push_cast at h1 h2
    rw [pow_succ] at h2
    unfold L
    exact ⟨h1,by linarith⟩
  let f := fun x : ℚ => log x.den / L * (2*H a)
  have sep (x) (hx : x ∈ s) (y) (hy : y ∈ s) (ne : x ≠ y) (xy : x.den ≤ y.den) :
      1 ≤ f y - f x := by
    have hg := gapLog a (ord x hx) (ord y hy) ne xy (large x hx)
    rw [div_le_iff₀ (by positivity)] at hg
    unfold f
    field_simp
    linarith [(den x hx).1]
  apply pack f
  · intro x hx
    have h := (div_lt_iff₀ lp).mpr (den x hx).2
    have l := lp.trans_le (den x hx).1
    unfold f
    push_cast
    exact ⟨by positivity,by linarith [mul_lt_mul_of_pos_right h hp]⟩
  · intro x hx y hy ne
    rcases le_total x.den y.den with h|h
    · rw [abs_sub_comm]; exact (sep x hx y hy ne h).trans (le_abs_self _)
    · exact (sep y hy x hx ne.symm h).trans (le_abs_self _)

/-- Ordinary rational counting, expressed on every finite subset of reduced values. -/
theorem ordinaryCount (tupleExclusion : Exclusion) (a : ℕ) (s : Finset ℚ) (hs : ∀ x ∈ s, Ordinary a x) :
    s.card ≤ 18*H a + (dim a*ell a)*(4*H a) := by
  let small := s.filter fun x => x.den < 2^(2*H a)
  let big := s.filter fun x => 2^(2*H a) ≤ x.den
  have cover : s ⊆ small ∪ big := by
    intro x hx
    simp only [small,big,mem_filter,mem_union,hx,true_and]
    exact lt_or_ge _ _
  have h₁ : small.card ≤ 18*H a := by
    have hh := sumFibers small (fun x => Nat.log 2 x.den) (range (2*H a)) 9 (by
      intro x hx
      exact mem_range.mpr ((Nat.log_lt_iff_lt_pow Nat.one_lt_two x.den_pos.ne').mpr
        (mem_filter.mp hx).2)) (by
      intro i _
      exact smallBlock a i _ (fun x h => hs x (mem_filter.mp (mem_filter.mp h).1).1)
        (fun _ h => (mem_filter.mp h).2))
    rw [card_range] at hh
    omega
  let f := fun x : ℚ => Nat.log 2 (Nat.log 2 x.den)
  have h₂ : big.card ≤ (dim a*ell a)*(4*H a) := by
    have marked : ∀ j ∈ big.image f, Marked a 2 1 j := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      obtain ⟨hq,hh⟩ := hs x (mem_filter.mp hx).1
      have l : 1 ≤ Nat.log 2 x.den :=
        (Nat.le_log_iff_pow_le Nat.one_lt_two x.den_pos.ne').mpr hq
      refine .inr ⟨x.num,x.den,⟨hq,⟨x.den,0,x.den_pos,by simp,by simp⟩,?_⟩,?_,?_⟩
      · rwa [Rat.cast_def,show (2:ℝ) = 1+1 by norm_num] at hh
      · exact (Nat.le_log_iff_pow_le Nat.one_lt_two x.den_pos.ne').mp
          (Nat.pow_log_le_self _ (by omega))
      · have h := Nat.lt_pow_succ_log_self Nat.one_lt_two (Nat.log 2 x.den)
        rw [pow_succ] at h
        unfold f
        exact ((Nat.log_lt_iff_lt_pow Nat.one_lt_two x.den_pos.ne').mp (by omega)).le
    refine (sumFibers big f (big.image f) (4*H a) (fun _ h => mem_image_of_mem f h)
      ?_).trans (Nat.mul_le_mul_right _ (markingBound tupleExclusion a 2 le_rfl 1 zero_le_one le_rfl _ marked))
    intro j _
    exact largeBlock a j _ (fun x h => hs x (mem_filter.mp (mem_filter.mp h).1).1)
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2) (fun _ h => (mem_filter.mp h).2)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add h₁ h₂))

theorem ordinaryPolynomial (tupleExclusion : Exclusion) (a : ℕ) (s : Finset ℚ) (hs : ∀ x ∈ s, Ordinary a x) :
    s.card ≤ 18*H a + (964*409600)*(a+6)^2*H a^3 := by
  refine (ordinaryCount tupleExclusion a s hs).trans (Nat.add_le_add_left ?_ _)
  exact (Nat.mul_le_mul_right _ (loss_bound a)).trans (le_of_eq (by ring))

end PiExchange
