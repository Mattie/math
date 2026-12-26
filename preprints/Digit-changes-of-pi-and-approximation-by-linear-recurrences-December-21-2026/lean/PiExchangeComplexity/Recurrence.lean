import PiExchangeComplexity.Lag
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PiExchange
open Filter Finset Real

/-- Digit words with an affine real recurrence of order d on the prefix
of length N. The last participating index m may be smaller than d,
so this includes every nontrivial affine relation on length-(d+1) windows.
At order zero this says the word is constant there. -/
def AffineWord {b : ℕ} (v : ℕ → Fin b) (N d : ℕ) : Prop :=
  ∃ m : ℕ, m ≤ d ∧ ∃ c : ℝ, ∃ A : Fin m → ℝ, ∀ n : ℕ, n+d < N →
    ((v (n+m)).val:ℝ) = c + ∑ i, A i * ((v (n+i.val)).val:ℝ)

/-- Number of places where the prefix and the comparison word differ. -/
noncomputable def wordDistance {b : ℕ} (v : ℕ → Fin b) (N : ℕ) :=
  ((range N).filter fun n => digit b n ≠ (v n).val).card

/-- Length of coefficient words used by the pigeonhole argument. -/
def recurrenceWidth (d : ℕ) := 5*(d+1)

namespace AffineWord
variable {L b d N M l : ℕ}

def coeffRange (b d : ℕ) := b*(d+1)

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

theorem width_pos (d : ℕ) : 0 < recurrenceWidth d := by
  unfold recurrenceWidth
  positivity

private theorem capacity (hb : 2 ≤ b) (d : ℕ) :
    (recurrenceWidth d*(coeffRange b d*b))^(d+1) < (coeffRange b d)^recurrenceWidth d := by
  let M := coeffRange b d
  have hm : 2 ≤ M := hb.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h3 : 5 < M^3 := (by decide : 5 < 2^3).trans_le (Nat.pow_le_pow_left hm _)
  have h : recurrenceWidth d*(coeffRange b d*b) < M^5 := by
    calc
      recurrenceWidth d*(coeffRange b d*b) = 5*M^2 := by unfold M coeffRange recurrenceWidth; ring
      _ < M^3*M^2 := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
      _ = _ := by ring
  change _ < M^(5*(d+1))
  rw [pow_mul]
  exact Nat.pow_lt_pow_left h (by omega)

private theorem collide (hb : 2 ≤ b) (d : ℕ) (v : ℕ → Fin b) :
    ∃ u w : Fin (recurrenceWidth d) → Fin (coeffRange b d), u ≠ w ∧ mass u = mass w ∧
      ∀ j < d, response u v j = response w v j := by
  let L := recurrenceWidth d
  let M := coeffRange b d
  let key (u : Fin L → Fin M) : Fin (d+1) → Fin (L*(M*b)) :=
    Fin.cases ⟨mass u,mass_bound (width_pos d) hb u⟩
      (fun j => ⟨response u v j.val,response_bound (width_pos d) hb u v j.val⟩)
  have card : Fintype.card (Fin (d+1) → Fin (L*(M*b))) < Fintype.card (Fin L → Fin M) := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using capacity hb d
  obtain ⟨u,w,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key card
  refine ⟨u,w,ne,?_,?_⟩
  · simpa only [key,Fin.cases_zero] using congrArg Fin.val (congrFun eq 0)
  · intro j h
    simpa only [key, Fin.cases_succ] using congrArg Fin.val (congrFun eq (Fin.succ ⟨j,h⟩))

/-- Equality of the initial responses and of the coefficient sums propagates
along every window with d places of padding in the prefix. -/
private theorem propagate {v : ℕ → Fin b} (h : AffineWord v N d) (u w : Fin L → Fin M)
    (he : mass u = mass w) (hj : ∀ j < d, response u v j = response w v j) :
    ∀ n, n+L+d ≤ N → response u v n = response w v n := by
  obtain ⟨m,hm,c,A,rec⟩ := h
  have step (f : Fin L → Fin M) (x : ℕ) (hx : x+d+L ≤ N) :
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
    by_cases hd : n < d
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

private theorem initial (hb : 2 ≤ b) {v : ℕ → Fin b} (h : AffineWord v N d) :
    ∃ f : Fin (recurrenceWidth d) → ℤ, (∃ i, f i ≠ 0) ∧
      (∀ i, |f i| < (coeffRange b d:ℤ)) ∧
      ∀ n, n+recurrenceWidth d+d ≤ N → applyAt f v n = 0 := by
  obtain ⟨u,w,ne,he,hj⟩ := collide hb d v
  have eq := propagate h u w he hj
  let f (i : Fin (recurrenceWidth d)) := ((u i).val:ℤ) - (w i).val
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

/-- The total possible response fits in L base-b digits. -/
private theorem height (hb : 2 ≤ b) (d : ℕ) :
    recurrenceWidth d * (coeffRange b d * b) ≤ b^recurrenceWidth d := by
  have hd : d+1 ≤ b^d := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)
  have five : 5 ≤ b^3 := (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left hb _)
  calc
    _ = 5*(d+1)^2*b^2 := by unfold recurrenceWidth coeffRange; ring
    _ ≤ b^3*(b^d)^2*b^2 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul five (Nat.pow_le_pow_left hd _))
    _ = b^(2*d+5) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold recurrenceWidth; omega)

private theorem apply_bound (hM : L*(M*b) ≤ b^L) {f : Fin l → ℤ} (hl : l ≤ L)
    (hf : ∀ i, |f i| < (M:ℤ)) (v : ℕ → Fin b) (n : ℕ) :
    |applyAt f v n| ≤ (b:ℤ)^L := by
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
private theorem strip {S : ℕ} (hb : 2 ≤ b) (hm : 0 < M) (hM : L*(M*b) ≤ b^L)
    (hS : L ≤ S) (v : ℕ → Fin b) (hl : l ≤ L) (f : Fin l → ℤ)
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

private theorem mass_small (hb : 2 ≤ b) (hM : L*(M*b) ≤ b^L)
    {f : Fin l → ℤ} (hl : l ≤ L) (hf : ∀ i, |f i| < (M:ℤ)) :
    ∑ i, |f i| ≤ (b:ℤ)^L := by
  have h : l*M ≤ b^L :=
    (Nat.mul_le_mul hl (Nat.le_mul_of_pos_right _ (by omega : 0 < b))).trans hM
  calc
    _ ≤ ∑ _ : Fin l, (M:ℤ) := sum_le_sum fun i _ => (hf i).le
    _ = (l:ℤ)*M := by simp
    _ ≤ _ := by exact_mod_cast h

private theorem value_bound (hb : 2 ≤ b) (hM : L*(M*b) ≤ b^L)
    {f : Fin l → ℤ} (hl : l ≤ L) (hf : ∀ i, |f i| < (M:ℤ)) :
    value b f ≤ (b:ℤ)^(2*L) := by
  calc
    _ ≤ ∑ i, |f i| * (b:ℤ)^L := by
      unfold value
      apply sum_le_sum
      intro i _
      exact mul_le_mul (le_abs_self _) (by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < b) (i.isLt.le.trans hl))
        (by positivity) (abs_nonneg _)
    _ = (∑ i, |f i|) * (b:ℤ)^L := (sum_mul ..).symm
    _ ≤ (b:ℤ)^L * (b:ℤ)^L :=
      mul_le_mul_of_nonneg_right (mass_small hb hM hl hf) (by positivity)
    _ = _ := by rw [← pow_add, two_mul]

/-- A small integer annihilator of nonzero value at b exists for every
sufficiently long prefix with a real affine relation. -/
theorem annihilator (hb : 2 ≤ b) {v : ℕ → Fin b} (h : AffineWord v N d)
    (hN : 2*recurrenceWidth d+d ≤ N) :
    ∃ l ≤ recurrenceWidth d, ∃ f : Fin l → ℤ,
      0 < value b f ∧ (∀ i, |f i| < (coeffRange b d:ℤ)) ∧
      ∀ n, n+recurrenceWidth d+d ≤ N → applyAt f v n = 0 := by
  obtain ⟨f,ne,hf,z⟩ := initial hb h
  let S := N-(recurrenceWidth d+d)
  have hS : recurrenceWidth d ≤ S := by unfold S; omega
  have hm : 0 < coeffRange b d := by unfold coeffRange; positivity
  obtain ⟨l,hl,g,gn,hg,gz⟩ := strip hb hm (height hb d) hS v le_rfl f ne hf
    (fun n hn => z n (by unfold S at hn; omega))
  rcases lt_or_gt_of_ne gn with neg|pos
  · refine ⟨l,hl,fun i => -g i,?_,?_,?_⟩
    · simpa only [value, neg_mul, sum_neg_distrib, neg_pos] using neg
    · intro i
      rw [abs_neg]
      exact hg i
    · intro n hn
      simpa only [applyAt, neg_mul, sum_neg_distrib, neg_eq_zero] using
        gz n (by unfold S; omega)
  · exact ⟨l,hl,g,pos,hg,fun n hn => gz n (by unfold S; omega)⟩

private noncomputable def blockTail (b : ℕ) (f : Fin l → ℤ) (n : ℕ) : ℝ :=
  ∑ i, (f i:ℝ) * tailAt b (n+i.val)

private noncomputable def blockFloor (b : ℕ) (f : Fin l → ℤ) (n : ℕ) : ℤ :=
  ∑ i, f i * (⌊π * (b:ℝ)^(n+i.val)⌋₊:ℤ)

private theorem blockTail_eq (b : ℕ) (f : Fin l → ℤ) (n : ℕ) :
    (value b f:ℝ) * (b:ℝ)^n * π - (blockFloor b f n:ℝ) = blockTail b f n := by
  unfold value blockFloor blockTail tailAt
  push_cast
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

private theorem blockTail_bound (hb : 2 ≤ b) (hM : L*(M*b) ≤ b^L)
    {f : Fin l → ℤ} (hl : l ≤ L) (hf : ∀ i, |f i| < (M:ℤ)) (n : ℕ) :
    |blockTail b f n| ≤ (b:ℝ)^L := by
  unfold blockTail
  refine (abs_sum_le_sum_abs ..).trans ?_
  have bound : ∑ i, |(f i:ℝ)| ≤ (b:ℝ)^L := by
    exact_mod_cast mass_small hb hM hl hf
  refine le_trans ?_ bound
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (tailAt_bounds ..).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (tailAt_bounds ..).2.le

private theorem blockTail_step (hb : 2 ≤ b) (f : Fin l → ℤ) (v : ℕ → Fin b)
    (n : ℕ) (h : ∀ i < l, digit b (n+i) = (v (n+i)).val) :
    (b:ℝ)*blockTail b f n = blockTail b f (n+1) + (applyAt f v n:ℝ) := by
  unfold blockTail applyAt
  push_cast
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm, tailAt_step b hb, h _ i.isLt, show n+1+i.val = n+i.val+1 by omega]
  ring

/-- The response vanishes at all T starts. Hence the weighted tail is
multiplied exactly by bᵀ over this interval. -/
private theorem shift (hb : 2 ≤ b) (f : Fin l → ℤ) (v : ℕ → Fin b)
    (n T : ℕ) (zero : ∀ k < T, applyAt f v (n+k) = 0)
    (same : ∀ k < T, ∀ i < l, digit b (n+k+i) = (v (n+k+i)).val) :
    (b:ℝ)^T * blockTail b f n = blockTail b f (n+T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pow_succ', mul_assoc, ih (fun k hk => zero k (by omega))
      (fun k hk => same k (by omega)), blockTail_step hb f v _ (same T (by omega)),
      zero T (by omega), ← Nat.add_assoc, Int.cast_zero, add_zero]

private theorem mark (hb : 2 ≤ b) {f : Fin l → ℤ} (hl : l ≤ recurrenceWidth d)
    (pos : 0 < value b f) (hf : ∀ i, |f i| < (coeffRange b d:ℤ))
    {v : ℕ → Fin b} (zero : ∀ n, n+recurrenceWidth d+d ≤ N → applyAt f v n = 0)
    (a j n r : ℕ) (scale : H a*r = 2^j) (hr : 2*recurrenceWidth d+d < r)
    (hn : 2^j ≤ n) (hn' : n < 2*2^j) (fit : n+7*r ≤ N)
    (same : ∀ k < 7*r, digit b (n+k) = (v (n+k)).val) : Marked a b (u a) j := by
  let L := recurrenceWidth d
  let c := (value b f).toNat
  have ec : (c:ℤ) = value b f := Int.toNat_of_nonneg pos.le
  have low : 1 ≤ c := by omega
  have hi : c ≤ b^r := by
    have hc : (c:ℤ) ≤ (b:ℤ)^(2*L) := ec.le.trans (value_bound hb (height hb d) hl hf)
    exact (by exact_mod_cast hc : c ≤ b^(2*L)).trans
      (Nat.pow_le_pow_right (by omega) (by unfold L; omega))
  apply markOfSmallCofactor a b j n r c (blockFloor b f n) hb scale hn hn' low hi
  have ev : (c:ℝ) = (value b f:ℝ) := by exact_mod_cast ec
  rw [Nat.cast_mul, Nat.cast_pow, ev, blockTail_eq]
  let T := 6*r+L
  have e := shift hb f v n T
    (fun k hk => zero _ (by unfold T L at hk; omega))
    (fun k hk i hi => by
      rw [Nat.add_assoc]
      exact same _ (by unfold T L at hk; omega))
  have e' : (b:ℝ)^T * |blockTail b f n| ≤ (b:ℝ)^L := by
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^T), ← abs_mul, e]
    exact blockTail_bound hb (height hb d) hl hf _
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (b:ℝ)^L)
  rw [mul_one, ← mul_assoc, ← pow_add, add_comm L]
  exact e'

end AffineWord

/-- The padding covers the input width, the coefficient height and
the d possibly unused positions at the right endpoint. -/
def recurrencePadding (d : ℕ) := 11*(d+1)

theorem recurrencePadding_pos (d : ℕ) : 0 < recurrencePadding d := by
  unfold recurrencePadding
  positivity

/-- A finite lower bound for the distance to every word obeying an affine
relation on its length-(d+1) windows, with arbitrary real coefficients. -/
theorem finiteRecurrenceDistance (ex : Exclusion) (a b N d X : ℕ) (hb : 2 ≤ b)
    (hx : 0 < X) (hN : X*recurrencePadding d ≤ N) (v : ℕ → Fin b) (hv : AffineWord v N d) :
    H a / 7 * (Nat.log 2 X - (a+1) - dim a*ell a) ≤ wordDistance v N := by
  have bound : 2*recurrenceWidth d+d ≤ recurrencePadding d := by
    unfold recurrenceWidth recurrencePadding
    omega
  have hn := bound.trans ((Nat.le_mul_of_pos_left _ hx).trans hN)
  obtain ⟨l,hl,f,pos,hf,zero⟩ := hv.annihilator hb hn
  apply finitePaddedCells ex a b N _ X hb (recurrencePadding_pos d) hx hN
  intro j n r scale hr hn hn' fit miss
  exact AffineWord.mark hb hl pos hf zero a j n r scale (bound.trans_lt hr) hn hn' fit
    (fun k hk => not_not.mp (miss k hk))

/-- Uniform in all bases and orders once N divided by the padding
is sufficiently large. -/
theorem padded_recurrence_distance (ex : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ b N d : ℕ, 2 ≤ b → X₀ ≤ N / recurrencePadding d →
      ∀ v : ℕ → Fin b, AffineWord v N d → c * F (N / recurrencePadding d) ≤ wordDistance v N := by
  obtain ⟨c,hc,ev⟩ := optimizePaddedCells
  obtain ⟨X₀,h⟩ := eventually_atTop.mp ev
  refine ⟨c,hc,X₀+1,?_⟩
  intro b N d hb hx v hv
  obtain ⟨a,ha⟩ := h (N / recurrencePadding d) (by omega)
  have le := finiteRecurrenceDistance ex a b N d (N / recurrencePadding d) hb
    (by omega) (Nat.div_mul_le_self ..) v hv
  exact ha.trans (by exact_mod_cast le)

/-- A uniform lower bound in terms of the ratio of prefix length to window
length. In particular the bound tends to infinity for every d = o(N). -/
theorem recurrence_distance (ex : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ b N d : ℕ, 2 ≤ b → X₀ ≤ N/(d+1) →
      ∀ v : ℕ → Fin b, AffineWord v N d → c * F (N/(d+1)) ≤ wordDistance v N := by
  obtain ⟨c,hc,X₀,h⟩ := padded_recurrence_distance ex
  let α : ℝ := 1/2
  have ha : α < 1 := by unfold α; norm_num
  have hp : 0 < (1-α)/2 := by linarith
  have grow : Tendsto (fun X : ℕ => (X:ℝ)^α) atTop atTop :=
    (tendsto_rpow_atTop (by unfold α; norm_num : 0 < α)).comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((F_div_power α ha X₀).and (grow.eventually_ge_atTop 11))
  refine ⟨c * ((1-α)/2)^(3/2:ℝ),by positivity,K,?_⟩
  intro b N d hb hx v hv
  obtain ⟨comp,large⟩ := hK _ hx
  obtain ⟨low,le⟩ := comp 11 (by decide) (by norm_num; exact large)
  rw [Nat.div_div_eq_div_mul, mul_comm (d+1) 11] at low le
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left le hc.le).trans (h b N d hb low v hv)

/-- A uniform distance from all affine recurrences of order at most N^α.
The coefficients, the comparison word and the base may all depend on N. -/
theorem recurrence_distance_power (ex : Exclusion) (α : ℝ) (h₀ : 0 ≤ α) (hα : α < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ b d : ℕ, 2 ≤ b → (d:ℝ) ≤ (N:ℝ)^α →
      ∀ v : ℕ → Fin b, AffineWord v N d → c*F N ≤ wordDistance v N := by
  obtain ⟨c,hc,X₀,h⟩ := recurrence_distance ex
  let β := (1+α)/2
  have lt : β < 1 := by unfold β; linarith
  have hp : 0 < (1-β)/2 := by linarith
  have hg : 0 < β-α := by unfold β; linarith
  have grow : Tendsto (fun N : ℕ => (N:ℝ)^(β-α)) atTop atTop :=
    (tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop
  refine ⟨c * ((1-β)/2)^(3/2:ℝ),by positivity,?_⟩
  filter_upwards [grow.eventually_ge_atTop 2, F_div_power β lt X₀,
    eventually_ge_atTop 1] with N large comp hn
  intro b d hb hd v hv
  have fit : ((d+1:ℕ):ℝ) ≤ (N:ℝ)^β := by
    have np : (1:ℝ) ≤ N := by exact_mod_cast hn
    calc
      _ ≤ 2*(N:ℝ)^α := by push_cast; linarith [Real.one_le_rpow np h₀]
      _ ≤ (N:ℝ)^(β-α)*(N:ℝ)^α := mul_le_mul_of_nonneg_right large (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]
  obtain ⟨hx,le⟩ := comp _ (Nat.succ_pos d) fit
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left le hc.le).trans (h b N d hb hx v hv)

/-- Linear-order lower bound robust under any prescribed number of changes.
The constant is explicit but very large. -/
theorem recurrence_order (ex : Exclusion) (b N d T : ℕ) (hb : 2 ≤ b)
    (v : ℕ → Fin b) (hv : AffineWord v N d) (close : wordDistance v N < T) :
    N < (11 * 2^(4+dim 3*ell 3+T)) * (d+1) := by
  by_contra! low
  let J := 4 + dim 3*ell 3 + T
  have fit : 2^J * recurrencePadding d ≤ N := by
    unfold recurrencePadding J
    exact le_trans (le_of_eq (by ring)) low
  have finite := finiteRecurrenceDistance ex 3 b N d (2^J) hb (by positivity) fit v hv
  rw [Nat.log_pow (by decide : 1 < 2), show H 3 / 7 = 1 by decide, one_mul] at finite
  have eq : J - (3+1) - dim 3 * ell 3 = T := by
    unfold J
    rw [add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  rw [eq] at finite
  exact close.not_ge finite

#print axioms AffineWord.annihilator
#print axioms finiteRecurrenceDistance
#print axioms recurrence_distance
#print axioms recurrence_distance_power
#print axioms recurrence_order

end PiExchange
