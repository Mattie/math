/- Adapted from PiExchangeComplexity.Ordinary in revision 7 (Apache-2.0). -/
import PiExchangeComplexity.PiDigits

namespace PiClose
open Real Finset Filter
open scoped Topology

def OrdinaryApprox (ε : ℝ) (x : ℚ) : Prop :=
  2 ≤ x.den ∧ |π - (x : ℝ)| ≤ (x.den : ℝ) ^ (-(2 + ε))

def OrdinarySet (ε : ℝ) : Set ℚ := {x | OrdinaryApprox ε x}

theorem ordinarySet_finite {ε : ℝ} (hp : 0 < ε) (hle : ε ≤ 1) :
    (OrdinarySet ε).Finite :=
  (PiDigits.rational_count ε hp hle).1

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

private theorem smallBlock (ε : ℝ) (hε : 0 ≤ ε) (j : ℕ) (s : Finset ℚ) (ord : ∀ x ∈ s, OrdinaryApprox ε x)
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

    have h : |(x:ℝ)-π| ≤ 1/Q^2 := by
      rw [abs_sub_comm]
      refine hh.2.trans ((Real.rpow_le_rpow_of_exponent_le hem
        (by linarith : -(2+ε) ≤ -(2:ℝ))).trans ?_)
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

theorem ordinary_gap_log {ε : ℝ} (hε : 0 ≤ ε) {x y : ℚ} (ox : OrdinaryApprox ε x) (oy : OrdinaryApprox ε y)
    (ne : x ≠ y) (xy : x.den ≤ y.den) :
    (1 + ε) * log x.den - log 2 ≤ log y.den := by
  have xp : (1:ℝ) ≤ x.den := by exact_mod_cast x.den_pos
  have yp : (1:ℝ) ≤ y.den := by exact_mod_cast y.den_pos

  have ap : |(x:ℝ)-y| ≤ 2*(x.den:ℝ)^(-(2+ε)) := by
    have h := oy.2.trans (Real.rpow_le_rpow_of_nonpos (by positivity)
      (show (x.den:ℝ) ≤ y.den by exact_mod_cast xy) (by linarith))
    linarith [abs_sub_le (x:ℝ) π y,abs_sub_comm π (x:ℝ),ox.2]
  have h := (apart ne).trans (mul_le_mul_of_nonneg_right ap
    (by positivity : 0 ≤ (x.den:ℝ)*y.den))
  have hl := log_nonneg h
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity)] at hl
  linarith

/-- The dyadic part of the small-denominator count. -/
theorem ordinary_small_packing {ε B : ℝ} (hε : 0 ≤ ε)
    (s : Finset ℚ) (hs : ∀ x ∈ s, OrdinaryApprox ε x)
    (height : ∀ x ∈ s, log x.den ≤ B) :
    s.card ≤ (⌊B / log 2⌋₊ + 1) * 9 := by
  rw [← card_range (⌊B / log 2⌋₊ + 1)]
  apply sumFibers s (fun x => Nat.log 2 x.den) (range (⌊B / log 2⌋₊ + 1))
  · intro x hx
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    have hd : (2 : ℝ) ^ Nat.log 2 x.den ≤ (x.den : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 x.den_pos.ne'
    have hlog := Real.log_le_log (by positivity) hd
    rw [Real.log_pow] at hlog
    apply Nat.le_floor
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (hlog.trans (height x hx))
  · intro j _
    apply smallBlock ε hε j
    · intro x hx
      exact hs x (mem_filter.mp hx).1
    · intro x hx
      exact (mem_filter.mp hx).2

theorem ordinary_gap_loglog {ε : ℝ} (hε : 0 < ε) {x y : ℚ}
    (ox : OrdinaryApprox ε x) (oy : OrdinaryApprox ε y)
    (ne : x ≠ y) (hxy : x.den ≤ y.den)
    (hx : 2 * log 2 / ε ≤ log x.den) :
    log (1 + ε / 2) ≤ log (log y.den) - log (log x.den) := by
  have hpos : 0 < log (x.den : ℝ) :=
    (div_pos (by positivity : 0 < 2 * log 2) hε).trans_le hx
  have hh := (div_le_iff₀ hε).mp hx
  have hg := ordinary_gap_log hε.le ox oy ne hxy
  have hstep : (1 + ε / 2) * log x.den ≤ log y.den := by nlinarith
  have hl := Real.log_le_log (mul_pos (by positivity) hpos) hstep
  rw [log_mul (by positivity) hpos.ne'] at hl
  linarith

/-- Packing by normalized double-logarithmic height above the dyadic range. -/
theorem ordinary_medium_packing {ε B : ℝ} (hε : 0 < ε)
    (s : Finset ℚ) (hs : ∀ x ∈ s, OrdinaryApprox ε x)
    (height : ∀ x ∈ s, 2 * log 2 / ε ≤ log x.den ∧ log x.den ≤ B) :
    s.card ≤
      ⌊(log B - log (2 * log 2 / ε)) / log (1 + ε / 2)⌋₊ + 1 := by
  let T := 2 * log 2 / ε
  let g := log (1 + ε / 2)
  have hT : 0 < T := div_pos (by positivity) hε
  have hg : 0 < g := Real.log_pos (by linarith)
  let f : ℚ → ℝ := fun x => (log (log x.den) - log T) / g
  have orderGap {x y : ℚ} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y)
      (hxy : x.den ≤ y.den) : 1 ≤ f y - f x := by
    have hh := ordinary_gap_loglog hε (hs x hx) (hs y hy) hne hxy (height x hx).1
    dsimp [f]
    rw [← sub_div, le_div_iff₀ hg, one_mul]
    dsimp [g] at *
    linarith
  apply pack f
  · intro x hx
    have h₁ := Real.log_le_log hT (height x hx).1
    have h₂ := Real.log_le_log (hT.trans_le (height x hx).1) (height x hx).2
    refine ⟨div_nonneg (sub_nonneg.mpr h₁) hg.le, ?_⟩
    push_cast
    exact (div_le_div_of_nonneg_right (sub_le_sub_right h₂ _) hg.le).trans_lt
      (Nat.lt_floor_add_one _)
  · intro x hx y hy hne
    rcases le_total x.den y.den with h | h
    · rw [abs_sub_comm]
      exact (orderGap hx hy hne h).trans (le_abs_self _)
    · exact (orderGap hy hx hne.symm h).trans (le_abs_self _)

theorem ordinary_rounded_gap {ε M : ℝ} (hε : 0 ≤ ε) (hM : 4 ≤ M) {x y : ℚ}
    (ox : OrdinaryApprox ε x) (oy : OrdinaryApprox ε y)
    (ne : x ≠ y) (hxy : x.den ≤ y.den) (hx : M ≤ log x.den) :
    (1 + ε) * exp (-4 / M) ≤ (⌈log (y.den : ℝ)⌉₊ : ℝ) / ⌈log (x.den : ℝ)⌉₊ := by
  have hMp : 0 < M := by linarith
  have hz : 0 < log (x.den : ℝ) := hMp.trans_le hx
  have hl : log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hnum : 0 ≤ (1 + ε) * log (x.den : ℝ) - log 2 := by nlinarith
  have hg := ordinary_gap_log hε ox oy ne hxy
  have hexp : exp (-4 / M) ≤ 1 / (1 + 4 / M) := by
    rw [show -4 / M = -(4 / M) by ring, exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _))
  have habs : (1 + ε) / (1 + 4 / M) ≤
      ((1 + ε) * log (x.den : ℝ) - log 2) / (log (x.den : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have key : 4 + 4 * ε ≤ (1 + ε) * log (x.den : ℝ) * (4 / M) := by
      calc
        4 + 4 * ε = (1 + ε) * M * (4 / M) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
    have hb : log 2 * (1 + 4 / M) ≤ 2 := by
      have h₄ : 4 / M ≤ 1 := (div_le_one hMp).mpr hM
      nlinarith [mul_le_mul_of_nonneg_right hl.le (show 0 ≤ 1 + 4 / M by positivity)]
    nlinarith
  calc
    _ ≤ (1 + ε) / (1 + 4 / M) := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hexp (show 0 ≤ 1 + ε by positivity)
    _ ≤ ((1 + ε) * log (x.den : ℝ) - log 2) / (log (x.den : ℝ) + 1) := habs
    _ ≤ _ := by
      exact div_le_div₀ (by positivity) (hg.trans (Nat.le_ceil _))
        (hz.trans_le (Nat.le_ceil _)) (Nat.ceil_lt_add_one hz.le).le

end PiClose