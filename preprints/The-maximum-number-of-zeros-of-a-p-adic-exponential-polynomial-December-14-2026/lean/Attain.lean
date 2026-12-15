module

public import Moments
public import SplitDigits
public import Triangle
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

/-!
# A sharp split Hasse row

On the binomial side, multiply the row polynomial by one linear factor at
a time. On the power side, adjoin a point and reverse the moment shift. The
two constructions meet at the prescribed top moment of each active level.
-/

namespace Expo.Attain

open Finset Moments

variable {R : Type*} [Field R]

/-- Adjoining one point raises the first prescribed moment by one. Divide each
old weight by `x i - x (k + 1)` and choose the new weight to make the sum zero. -/
theorem power_weights (x : ℕ → R) (a : R) {k : ℕ}
    (hx : ∀ i j, i < j → j ≤ k → x i ≠ x j) :
    ∃ w : ℕ → R, (∀ j, j < k → power (range (k + 1)) x w j = 0) ∧
      power (range (k + 1)) x w k = a := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ a, fun j hj ↦ by omega, ?_⟩
    simp [power]
  | succ k ih =>
    obtain ⟨v, hv, ha⟩ := ih (fun i j hij hj ↦ hx i j hij (by omega))
    let z := fun i ↦ v i / (x i - x (k + 1))
    let w := fun i ↦ if i = k + 1 then -(∑ l ∈ range (k + 1), z l) else z i
    have hw : ∀ i ∈ range (k + 1), w i = z i := by
      intro i hi
      simp [w, (mem_range.mp hi).ne]
    have h0 : power (range (k + 1 + 1)) x w 0 = 0 := by
      unfold power
      simp only [pow_zero, one_smul]
      rw [sum_range_succ, sum_congr rfl hw]
      simp [w]
    have hshift (j : ℕ) :
        power (range (k + 1 + 1)) x w (j + 1) -
        x (k + 1) • power (range (k + 1 + 1)) x w j = power (range (k + 1)) x v j := by
      rw [← power_shift]
      unfold power
      rw [sum_range_succ]
      simp only [sub_self, zero_smul, smul_zero, add_zero]
      refine sum_congr rfl ?_
      intro i hi
      have hne := sub_ne_zero.mpr (hx i (k + 1) (mem_range.mp hi) le_rfl)
      rw [hw i hi, show (x i - x (k + 1)) • z i = v i from mul_div_cancel₀ _ hne]
    have hz : ∀ j, j < k + 1 → power (range (k + 1 + 1)) x w j = 0 := by
      intro j hj
      induction j with
      | zero => exact h0
      | succ j ih =>
        have h := hshift j
        rw [ih (by omega), smul_zero, sub_zero, hv j (by omega)] at h
        exact h
    refine ⟨w, hz, ?_⟩
    have h := hshift k
    rw [hz k (by omega), smul_zero, sub_zero, ha] at h
    exact h

/-- A column shift expresses `(d + 1) * row(v,d)` at row `d + 1`. -/
private theorem row_index {d s : ℕ} (hd : d + 1 ≤ s) (v : ℕ → R) :
    row R s (fun h ↦ (h : R) • v (h - 1)) (d + 1) =
      (↑(d + 1 : ℕ) : R) • row R s v d := by
  rw [row_eq_sum R _ hd, row_eq_sum R v (show d ≤ s by omega), sum_range_succ', smul_sum]
  simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero, Nat.add_sub_cancel]
  refine sum_congr rfl ?_
  intro h _
  rw [← mul_smul, ← mul_smul, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq, Nat.cast_mul]

/-- Apply a linear factor to the polynomial in the row index. -/
theorem row_factor {d s : ℕ} (hd : d ≤ s) (v : ℕ → R) (c : R) :
    row R s (fun h ↦ (c - h) • v h - (h : R) • v (h - 1)) d =
      (c - d) • row R s v d := by
  cases d with
  | zero => simp [row_eq_sum R _ hd]
  | succ d =>
    have hsub (f g : ℕ → R) :
        row R s (fun h ↦ f h - g h) (d + 1) = row R s f (d + 1) - row R s g (d + 1) := by
      simp only [row, smul_sub, sum_sub_distrib]
    rw [hsub (fun h ↦ (c - h) • v h) (fun h ↦ (h : R) • v (h - 1)),
      row_shift, row_index hd v, add_sub_cancel_right]

/-- Build the polynomial with roots `A + 1, …, A + B` in the binomial basis.
At most the first `B + 1` columns are used. -/
theorem binomial_weights (R : Type*) [Field R] {p s A B : ℕ} [CharP R p]
    (hsp : s < p) (hs : A + B ≤ s) :
    ∃ v : ℕ → R, (∀ h, B < h → v h = 0) ∧ row R s v A ≠ 0 ∧
      ∀ d, A < d → d ≤ A + B → row R s v d = 0 := by
  induction B with
  | zero =>
    refine ⟨fun h ↦ if h = 0 then 1 else 0, ?_, ?_, ?_⟩
    · intro h hh
      simp [hh.ne']
    · simp [row]
    · intro d hd hds
      omega
  | succ B ih =>
    obtain ⟨v, hv, ha, hz⟩ := ih (by omega)
    let c : R := ↑(A + B.succ)
    have hc : c - A ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      have := CharP.natCast_injOn_Iio R p (show A + B.succ < p by omega)
        (show A < p by omega) he
      omega
    refine ⟨fun h ↦ (c - h) • v h - (h : R) • v (h - 1), ?_, ?_, ?_⟩
    · intro h hh
      simp only [hv h (by omega), hv (h - 1) (by omega), smul_zero, sub_zero]
    · rw [row_factor (by omega)]
      exact mul_ne_zero hc ha
    · intro d hd hds
      rw [row_factor (by omega)]
      by_cases he : d = A + B.succ
      · rw [he, show c = ↑(A + B.succ) from rfl, sub_self, zero_smul]
      · rw [hz d hd (by omega), smul_zero]

/-- Realize each supported coefficient by a top power moment on the corresponding
active residues. Levels beyond the support have no active residues. -/
theorem level_weights {p s A B : ℕ} [CharP R p] (hsp : s < p) (hs : s = A + B)
    (v : ℕ → R) (hv : ∀ h, B < h → v h = 0) (h : ℕ) :
    ∃ z : ℕ → R,
      (∀ j, j < s - h → power ((range (s + 1)).filter fun i ↦ h < Triangle.multiplicity A B i)
        (fun i ↦ (i : R)) z j = 0) ∧
      power ((range (s + 1)).filter fun i ↦ h < Triangle.multiplicity A B i)
        (fun i ↦ (i : R)) z (s - h) = v h := by
  subst s
  rw [Triangle.active]
  by_cases hh : h ≤ B
  · have hr : Triangle.rows A B h = A + B - h + 1 := by
      unfold Triangle.rows
      split <;> omega
    rw [hr]
    apply power_weights
    intro i j hij hj he
    exact hij.ne (CharP.natCast_injOn_Iio R p (show i < p by omega) (show j < p by omega) he)
  · exact ⟨fun _ ↦ 0, by simp [Triangle.rows, hh, power, hv h (by omega)]⟩

/-- The constructed rows vanish below total degree `s`, then vanish above
units digit `A` in degree `s`, and survive at `(s,A)`. -/
theorem split_witness (R : Type*) [Field R] {p s A B : ℕ} [CharP R p]
    (hsp : s < p) (hs : s = A + B) :
    ∃ w : ℕ → ℕ → R,
      (∀ t, t < s → ∀ d, d ≤ t → splitRow
        (fun h ↦ (range (s + 1)).filter fun i ↦ h < Triangle.multiplicity A B i)
        (fun i ↦ (i : R)) w t d = 0) ∧
      splitRow (fun h ↦ (range (s + 1)).filter fun i ↦ h < Triangle.multiplicity A B i)
        (fun i ↦ (i : R)) w s A ≠ 0 ∧
      (∀ d, A < d → d ≤ s → splitRow
        (fun h ↦ (range (s + 1)).filter fun i ↦ h < Triangle.multiplicity A B i)
        (fun i ↦ (i : R)) w s d = 0) := by
  obtain ⟨v, hv, ha, hz⟩ := binomial_weights R hsp hs.ge
  let U := fun h ↦ (range (s + 1)).filter fun i ↦ h < Triangle.multiplicity A B i
  let x := fun i : ℕ ↦ (i : R)
  let w := fun h ↦ (level_weights hsp hs v hv h).choose
  have hw (h : ℕ) : (∀ j, j < s - h → power (U h) x (w h) j = 0) ∧
      power (U h) x (w h) (s - h) = v h := (level_weights hsp hs v hv h).choose_spec
  have top (d : ℕ) : splitRow U x w s d = row R s v d := by
    unfold splitRow
    rw [show (fun h ↦ power (U h) x (w h) (s - h)) = v from funext fun h ↦ (hw h).2]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro t ht d _
    change splitRow U x w t d = 0
    unfold splitRow row
    apply sum_eq_zero
    intro h hh
    rw [mem_range] at hh
    simp only [(hw h).1 (t - h) (by omega), smul_zero]
  · exact (top A).trans_ne ha
  · intro d hd hds
    exact (top d).trans (hz d hd (by omega))

/-- Each integer residue is fixed by Frobenius. -/
theorem nat_pow_char (R : Type*) [Field R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (i : ℕ) : (i : R) ^ p = i := by
  let : Fact p.Prime := ⟨hp⟩
  exact map_natCast (frobenius R p) i

/-- With the triangular multiplicities, the rows below digit sum `s` vanish
and `B * p + A` is the first nonzero two-digit exponent at sum `s`. -/
theorem hasse_witness (R : Type*) [Field R] {p s A B : ℕ} [CharP R p]
    (hp : p.Prime) (hsp : s < p) (hs : s = A + B) :
    (∑ i ∈ range (s + 1), Triangle.multiplicity A B i) =
      (B + 1) * (B + 2 + 2 * A) / 2 ∧
    ∃ w : ℕ → ℕ → R,
      (∀ t, t < s → ∀ d, d ≤ t → hasseRow (range (s + 1))
        (Triangle.multiplicity A B) (fun i ↦ (i : R)) w ((t - d) * p + d) = 0) ∧
      hasseRow (range (s + 1)) (Triangle.multiplicity A B)
        (fun i ↦ (i : R)) w (B * p + A) ≠ 0 ∧
      (∀ d, A < d → d ≤ s → hasseRow (range (s + 1))
        (Triangle.multiplicity A B) (fun i ↦ (i : R)) w ((s - d) * p + d) = 0) := by
  constructor
  · rw [hs, Triangle.total_multiplicity]
  obtain ⟨w, hlo, ha, hz⟩ := split_witness R hsp hs
  have hm : ∀ i ∈ range (s + 1), Triangle.multiplicity A B i ≤ p := by
    intro i _
    exact (min_le_left _ _).trans (show B + 1 ≤ p by omega)
  have hx : ∀ i ∈ range (s + 1), (i : R) ^ p = i := fun i _ ↦ nat_pow_char R hp i
  have he {t d : ℕ} (hd : d ≤ t) (hdp : d < p) :=
    hasse_eq_splitRow hp (range (s + 1)) (Triangle.multiplicity A B)
      (fun i ↦ (i : R)) w hm hx hd hdp
  refine ⟨w, ?_, ?_, ?_⟩
  · intro t ht d hd
    exact (he hd (by omega)).trans (hlo t ht d hd)
  · have h := he (show A ≤ s by omega) (by omega)
    rw [show s - A = B by omega] at h
    exact h.trans_ne ha
  · intro d hd hds
    exact (he hds (by omega)).trans (hz d hd hds)

/-- In digit-sum order, with the exponent breaking ties, the same weights
detect `B * p + A` against **all** earlier exponents. -/
theorem hasse_digit_witness (R : Type*) [Field R] {p s A B : ℕ} [CharP R p]
    (hp : p.Prime) (hsp : s < p) (hs : s = A + B) :
    (∑ i ∈ range (s + 1), Triangle.multiplicity A B i) =
      (B + 1) * (B + 2 + 2 * A) / 2 ∧
    ∃ w : ℕ → ℕ → R,
      hasseRow (range (s + 1)) (Triangle.multiplicity A B)
        (fun i ↦ (i : R)) w (B * p + A) ≠ 0 ∧
      ∀ j, (Nat.digits p j).sum < (Nat.digits p (B * p + A)).sum ∨
        (Nat.digits p j).sum = (Nat.digits p (B * p + A)).sum ∧ j < B * p + A →
        hasseRow (range (s + 1)) (Triangle.multiplicity A B)
          (fun i ↦ (i : R)) w j = 0 := by
  obtain ⟨hc, w, hlo, ha, hz⟩ := hasse_witness R hp hsp hs
  refine ⟨hc, w, ha, ?_⟩
  intro j hj
  have hm : ∀ i ∈ range (s + 1), Triangle.multiplicity A B i ≤ p := by
    intro i _
    exact (min_le_left _ _).trans (show B + 1 ≤ p by omega)
  have hx : ∀ i ∈ range (s + 1), (i : R) ^ p = i := fun i _ ↦ nat_pow_char R hp i
  obtain ⟨C, D, hle, _, hsum, hreduce⟩ := SplitDigits.compress hp j
  rw [hreduce _ (hasse_high_reduce hp _ _ _ w hm hx)]
  rw [hsum, SplitDigits.sum_two hp (show B < p by omega) (show A < p by omega)] at hj
  rcases hj with hlt | ⟨he, hlt⟩
  · have h := hlo (C + D) (by omega) D (by omega)
    rw [Nat.add_sub_cancel] at h
    exact h
  · -- If C = B then D = A, contradicting C * p + D ≤ j < B * p + A.
    have hcb : C < B := by
      by_contra h
      by_cases heq : C = B
      · subst C
        omega
      have hmul := Nat.mul_le_mul_right p (show B + 1 ≤ C by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have h := hz D (by omega) (by omega)
    rw [show s - D = C by omega] at h
    exact h

end Expo.Attain
