import Target
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short annihilator for a finite affine recurrence

The coefficient range M and the length L are adjustable. The budget H bounds
the logarithmic size of the responses, independently of the number of shifts.
The recurrence is used up to the final admissible window. The caller trims
any unused trailing positions before applying the lemma.
-/

namespace BinaryRank.ShortFilter
open Finset

variable {L b m N M l H R : ℕ}

/-- All starts up to the final possible one are included. -/
def Rule (v : ℕ → Fin b) (N m : ℕ) : Prop :=
  ∃ c : ℝ, ∃ A : Fin m → ℝ, ∀ n : ℕ, n+m < N →
    ((v (n+m)).val:ℝ) = c + ∑ i, A i * ((v (n+i.val)).val:ℝ)

def response (u : Fin L → Fin M) (v : ℕ → Fin b) (n : ℕ) :=
  ∑ i, (u i).val * (v (n+i.val)).val

def mass (u : Fin L → Fin M) := ∑ i, (u i).val

private theorem response_bound (hL : 0 < L) (hb : 2 ≤ b) (u : Fin L → Fin M)
    (v : ℕ → Fin b) (n : ℕ) : response u v n < L*(M*b) := by
  have ne : (univ : Finset (Fin L)).Nonempty := ⟨⟨0,hL⟩,mem_univ _⟩
  calc
    _ < ∑ _ : Fin L, M*b := by
      unfold response
      apply sum_lt_sum_of_nonempty ne
      intro i _
      exact (Nat.mul_le_mul_left _ (v (n+i.val)).isLt.le).trans_lt
        (Nat.mul_lt_mul_of_pos_right (u i).isLt (by omega))
    _ = _ := by simp

private theorem mass_bound (hL : 0 < L) (hb : 2 ≤ b) (u : Fin L → Fin M) :
    mass u < L*(M*b) := by
  have ne : (univ : Finset (Fin L)).Nonempty := ⟨⟨0,hL⟩,mem_univ _⟩
  calc
    _ < ∑ _ : Fin L, M*b := by
      unfold mass
      apply sum_lt_sum_of_nonempty ne
      exact fun i _ => (u i).isLt.trans_le (Nat.le_mul_of_pos_right _ (by omega))
    _ = _ := by simp

private theorem collide (hb : 2 ≤ b) (v : ℕ → Fin b)
    (hL : 0 < L) (capacity : (L*(M*b))^(m+1) < M^L) :
    ∃ u w : Fin L → Fin M, u ≠ w ∧ mass u = mass w ∧
      ∀ j < m, response u v j = response w v j := by
  let key (u : Fin L → Fin M) : Fin (m+1) → Fin (L*(M*b)) :=
    Fin.cases ⟨mass u,mass_bound hL hb u⟩
      (fun j => ⟨response u v j.val,response_bound hL hb u v j.val⟩)
  have card : Fintype.card (Fin (m+1) → Fin (L*(M*b))) < Fintype.card (Fin L → Fin M) := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using capacity
  obtain ⟨u,w,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key card
  refine ⟨u,w,ne,?_,?_⟩
  · simpa only [key,Fin.cases_zero] using congrArg Fin.val (congrFun eq 0)
  · intro j h
    simpa only [key, Fin.cases_succ] using congrArg Fin.val (congrFun eq (Fin.succ ⟨j,h⟩))

/-- Equality of the initial responses and of the coefficient sums propagates
through every complete window. -/
private theorem propagate {v : ℕ → Fin b} (h : Rule v N m) (u w : Fin L → Fin M)
    (he : mass u = mass w) (hj : ∀ j < m, response u v j = response w v j) :
    ∀ n, n+L ≤ N → response u v n = response w v n := by
  obtain ⟨c,A,rec⟩ := h
  have step (f : Fin L → Fin M) (x : ℕ) (hx : x+m+L ≤ N) :
      (response f v (x+m):ℝ) = (mass f:ℝ)*c + ∑ j, A j * (response f v (x+j.val):ℝ) := by
    unfold response mass
    push_cast
    rw [sum_mul]
    simp_rw [mul_sum]
    rw [sum_comm (s := univ (α := Fin m)), ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show x+m+i.val=x+i.val+m by omega, rec _ (by omega), mul_add, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show x+i.val+j.val=x+j.val+i.val by omega]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : n < m
    · exact hj n hd
    have nd : n-m+m = n := by omega
    apply Nat.cast_injective (R := ℝ)
    rw [← nd, step u (n-m) (by omega), step w (n-m) (by omega), he]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [ih (n-m+j.val) (by omega) (by omega)]

/-- The polynomial value at b and its response on the word. -/
def value (b : ℕ) (f : Fin l → ℤ) := ∑ i, f i * (b:ℤ)^i.val

def applyAt (f : Fin l → ℤ) (v : ℕ → Fin b) (n : ℕ) :=
  ∑ i, f i * ((v (n+i.val)).val:ℤ)

private theorem initial (hb : 2 ≤ b) {v : ℕ → Fin b} (h : Rule v N m)
    (hL : 0 < L) (capacity : (L*(M*b))^(m+1) < M^L) :
    ∃ f : Fin L → ℤ, (∃ i, f i ≠ 0) ∧ (∀ i, |f i| < (M:ℤ)) ∧
      ∀ n, n+L ≤ N → applyAt f v n = 0 := by
  obtain ⟨u,w,ne,he,hj⟩ := collide hb v hL capacity
  have eq := propagate h u w he hj
  let f (i : Fin L) := ((u i).val:ℤ) - (w i).val
  refine ⟨f,?_,?_,?_⟩
  · by_contra! hn
    apply ne
    funext i
    exact Fin.ext (by exact_mod_cast sub_eq_zero.mp (hn i))
  · intro i
    unfold f
    rw [abs_lt]
    have := (u i).isLt
    have := (w i).isLt
    omega
  · intro n hn
    have h' := congrArg (Nat.cast : ℕ → ℤ) (eq n hn)
    unfold response at h'
    push_cast at h'
    unfold applyAt f
    simp_rw [sub_mul]
    rw [sum_sub_distrib, h', sub_self]

private theorem value_step (b : ℕ) (f : Fin (l+1) → ℤ) :
    value b f = f 0 + b * value b (fun i : Fin l => f i.succ) := by
  unfold value
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

private theorem apply_step (v : ℕ → Fin b) (n : ℕ) (f : Fin (l+1) → ℤ) :
    applyAt f v n = f 0 * (v n).val + applyAt (fun i : Fin l => f i.succ) v (n+1) := by
  unfold applyAt
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show n+(i.val+1) = n+1+i.val by omega]

/-- Synthetic division by X−b with control of every intermediate coefficient.
In the induction the remainder is allowed to have the same size as a coefficient. -/
private theorem divide (hb : 2 ≤ b) (f : Fin (l+1) → ℤ) (hf : ∀ i, |f i| < (M:ℤ))
    (he : |value b f| < M) :
    ∃ q : Fin l → ℤ, (∀ i, |q i| < (M:ℤ)) ∧
      (value b f = 0 → (∀ i, q i = 0) → ∀ i, f i = 0) ∧
      ∀ v : ℕ → Fin b, ∀ n, applyAt f v n = value b f * (v n).val +
        applyAt q v (n+1) - b * applyAt q v n := by
  induction l with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,?_,?_⟩
    · intro h _ i
      have : i = 0 := Fin.ext (by omega)
      rw [this]
      simpa [value, Fin.sum_univ_succ] using h
    · intro v n
      simp [value, applyAt]
  | succ l ih =>
    let g : Fin (l+1) → ℤ := fun i => f i.succ
    have step : value b f = f 0 + b * value b g := value_step b f
    have bound : |value b g| < M := by
      have e : (b:ℤ) * |value b g| = |value b f - f 0| := by
        rw [step, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ b)]
      have left := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ b by exact_mod_cast hb)
        (abs_nonneg (value b g))
      linarith only [he, hf 0, left, e, abs_sub (value b f) (f 0)]
    obtain ⟨q,hq,hz,eq⟩ := ih g (fun i => hf i.succ) bound
    let q' : Fin (l+1) → ℤ := Fin.cons (value b g) q
    have h₀ : q' 0 = value b g := Fin.cons_zero ..
    have hs (i : Fin l) : q' i.succ = q i := Fin.cons_succ ..
    refine ⟨q',?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [h₀]; exact bound
      | succ i => rw [hs]; exact hq i
    · intro h hl i
      have z : value b g = 0 := h₀.symm.trans (hl 0)
      cases i using Fin.cases with
      | zero => rw [step, z, mul_zero, add_zero] at h; exact h
      | succ i => exact hz z (fun k => (hs k).symm.trans (hl _)) i
    · intro v n
      have aq (x : ℕ) : applyAt q' v x = value b g * (v x).val + applyAt q v (x+1) := by
        rw [apply_step, h₀, show (fun i : Fin l => q' i.succ) = q from funext hs]
      rw [apply_step v n f, show (fun i : Fin (l+1) => f i.succ) = g from rfl,
        eq v (n+1), step, aq, aq]
      ring

private theorem apply_bound (hM : L*(M*b) ≤ b^H) {f : Fin l → ℤ} (hl : l ≤ L)
    (hf : ∀ i, |f i| < (M:ℤ)) (v : ℕ → Fin b) (n : ℕ) :
    |applyAt f v n| ≤ (b:ℤ)^H := by
  unfold applyAt
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin l, (M:ℤ)*b := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ (v (n+i.val)).val)]
      exact mul_le_mul (hf i).le (by exact_mod_cast (v (n+i.val)).isLt.le)
        (by positivity) (by positivity)
    _ = (l:ℤ)*(M*b) := by simp
    _ ≤ _ := by exact_mod_cast (Nat.mul_le_mul_right _ hl).trans hM

/-- A bounded integer sequence cannot follow zₙ₊₁ = b zₙ for more
than L steps unless it vanishes. -/
private theorem geometric_zero {S : ℕ} (hb : 2 ≤ b) (hS : L ≤ S)
    (z : ℕ → ℤ) (bound : ∀ n, |z n| ≤ (b:ℤ)^L)
    (step : ∀ n, n ≤ S → z (n+1) = b*z n) :
    ∀ n, n ≤ S → z n = 0 := by
  have exactPow (n : ℕ) (hn : n ≤ S+1) : z n = (b:ℤ)^n * z 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [step _ (by omega), ih (by omega), pow_succ', mul_assoc]
  have zero : z 0 = 0 := by
    by_contra h
    have high := bound (L+1)
    rw [exactPow _ (by omega), abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ (b:ℤ)^(L+1))] at high
    have lo : (b:ℤ)^L < (b:ℤ)^(L+1) :=
      pow_lt_pow_right₀ (by exact_mod_cast (show 1 < b by omega)) (by omega)
    exact lo.not_ge ((le_mul_of_one_le_right (by positivity) (Int.one_le_abs h)).trans high)
  intro n hn
  rw [exactPow _ (by omega), zero, mul_zero]

/-- Repeatedly divide out X−b. The shorter integer relation stays valid
on the same interval and obeys the initial coefficient bound. -/
private theorem strip {S : ℕ} (hb : 2 ≤ b) (hm : 0 < M) (hM : L*(M*b) ≤ b^H)
    (hS : H ≤ S) (v : ℕ → Fin b) (hl : l ≤ L) (f : Fin l → ℤ)
    (ne : ∃ i, f i ≠ 0) (hf : ∀ i, |f i| < (M:ℤ))
    (zero : ∀ n, n ≤ S → applyAt f v n = 0) :
    ∃ l' ≤ L, ∃ g : Fin l' → ℤ, value b g ≠ 0 ∧ (∀ i, |g i| < (M:ℤ)) ∧
      ∀ n, n ≤ S → applyAt g v n = 0 := by
  induction l with
  | zero => obtain ⟨i,_⟩ := ne; exact Fin.elim0 i
  | succ l ih =>
    by_cases he : value b f = 0
    · obtain ⟨q,hq,hz,eq⟩ := divide hb f hf (by rw [he,abs_zero]; positivity)
      have nq : ∃ i, q i ≠ 0 := by
        by_contra! h
        obtain ⟨i,hi⟩ := ne
        exact hi (hz he h i)
      have ql : l ≤ L := by omega
      apply ih ql q nq hq
      refine geometric_zero hb hS (applyAt q v) (apply_bound hM ql hq v) ?_
      intro n hn
      have e := eq v n
      rw [zero n hn, he, zero_mul, zero_add] at e
      exact sub_eq_zero.mp e.symm
    · exact ⟨_,hl,f,he,hf,zero⟩

private theorem mass_small (hb : 2 ≤ b) (hM : L*(M*b) ≤ b^H)
    {f : Fin l → ℤ} (hl : l ≤ L) (hf : ∀ i, |f i| < (M:ℤ)) :
    ∑ i, |f i| ≤ (b:ℤ)^H := by
  have h : l*M ≤ b^H :=
    (Nat.mul_le_mul hl (Nat.le_mul_of_pos_right _ (by omega : 0 < b))).trans hM
  calc
    _ ≤ ∑ _ : Fin l, (M:ℤ) := sum_le_sum fun i _ => (hf i).le
    _ = (l:ℤ)*M := by simp
    _ ≤ _ := by exact_mod_cast h

private theorem value_bound (hb : 2 ≤ b) (hM : L*(M*b) ≤ b^H)
    {f : Fin l → ℤ} (hl : l ≤ L) (hf : ∀ i, |f i| < (M:ℤ)) :
    value b f ≤ (b:ℤ)^(H+L) := by
  calc
    _ ≤ ∑ i, |f i| * (b:ℤ)^L := by
      unfold value
      apply sum_le_sum
      intro i _
      exact mul_le_mul (le_abs_self _) (by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < b) (i.isLt.le.trans hl))
        (by positivity) (abs_nonneg _)
    _ = (∑ i, |f i|) * (b:ℤ)^L := (sum_mul ..).symm
    _ ≤ (b:ℤ)^H * (b:ℤ)^L :=
      mul_le_mul_of_nonneg_right (mass_small hb hM hl hf) (by positivity)
    _ = _ := by rw [← pow_add]

/-- Pigeonhole the responses, remove every factor X−b, and normalize the sign.
The same coefficients give a nonzero value at b and vanish on all starts
from zero through R. -/
theorem annihilator (hb : 2 ≤ b) {v : ℕ → Fin b} (h : Rule v N m)
    (hL : 0 < L) (hm : 0 < M) (capacity : (L*(M*b))^(m+1) < M^L)
    (bound : L*(M*b) ≤ b^H) (long : H ≤ R) (fit : R+L ≤ N) :
    ∃ l ≤ L, ∃ f : Fin l → ℤ, 0 < value b f ∧ value b f ≤ (b:ℤ)^(H+L) ∧
      (∑ i, |f i|) ≤ (b:ℤ)^H ∧ ∀ n, n ≤ R → applyAt f v n = 0 := by
  obtain ⟨f,ne,hf,z⟩ := initial hb h hL capacity
  obtain ⟨l,hl,g,gn,hg,gz⟩ := strip hb hm bound long v le_rfl f ne hf
    (fun n hn => z n (by omega))
  suffices ∃ u : Fin l → ℤ, 0 < value b u ∧ (∀ i, |u i| < (M:ℤ)) ∧
      ∀ n, n ≤ R → applyAt u v n = 0 by
    obtain ⟨u,pos,hu,zu⟩ := this
    exact ⟨l,hl,u,pos,value_bound hb bound hl hu,mass_small hb bound hl hu,zu⟩
  rcases lt_or_gt_of_ne gn with neg|pos
  · refine ⟨fun i => -g i,?_,?_,?_⟩
    · simpa only [value, neg_mul, sum_neg_distrib, neg_pos] using neg
    · intro i
      rw [abs_neg]
      exact hg i
    · intro n hn
      simpa only [applyAt, neg_mul, sum_neg_distrib, neg_eq_zero] using gz n hn
  · exact ⟨g,pos,hg,gz⟩

end BinaryRank.ShortFilter

#print axioms BinaryRank.ShortFilter.annihilator
