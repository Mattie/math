module

public import FibonacciBound.Series

@[expose] public section

/- An integer certificate for the common denominator. Each entry j
   represents a Fibonacci factorial of length floor(168n/j).
   Entries can repeat, and n need not clear the denominators. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace MeasureScout.Sieve

def block (L : List ℕ) (n : ℕ) : ℕ :=
  (L.map (fun j => ff (168*n/j))).prod

def floors (L : List ℕ) (u : ℕ) : ℕ := (L.map (fun j => u/j)).sum
def cost (L : List ℕ) : ℝ := (L.map (fun j => (168 / (j:ℝ))^2 / 2)).sum
def valid (L : List ℕ) := ∀ i ∈ L, 21 ≤ i

theorem positive (L : List ℕ) (n : ℕ) : 0 < block L n := by
  induction L with
  | nil => simp [block]
  | cons i l ih =>
    rw [show block (i :: l) n = ff (168*n/i) * block l n by simp [block]]
    exact Nat.mul_pos (ff_pos _) ih

theorem expansion (L : List ℕ) (n : ℕ) (h : valid L) :
    block L n = ∏ d ∈ Ioc 0 (14*n), step Nat.fib d ^ floors L (168*n/d) := by
  induction L with
  | nil => simp [block, floors]
  | cons j l ih =>
    have hj := h j (by simp)
    have hl : valid l := fun i hi => h i (by simp [hi])
    have hc : 168*n/j ≤ 14*n := by
      have hp : 0 < j := by omega
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      nlinarith
    rw [show block (j :: l) n = ff (168*n/j) * block l n by simp [block],
        ff_steps hc, ih hl, ← prod_mul_distrib]
    apply prod_congr rfl
    intro d _
    simp only [floors,List.map_cons,List.sum_cons, ← pow_add, Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm j d]

/-- Linear errors are harmless for a quadratic rate. -/
theorem block_cost (L : List ℕ) (n : ℕ) (h : valid L) :
    cost L * (n:ℝ)^2 - 20*L.length*(n:ℝ) ≤ lg (block L n) ∧
    lg (block L n) ≤ cost L * (n:ℝ)^2 := by
  induction L with
  | nil => norm_num [block,cost,lg]
  | cons j l ih =>
    have hj := h j (by simp)
    have hl : valid l := fun i hi => h i (by simp [hi])
    have he := ih hl
    let k := 168*n/j
    let x := 168/(j:ℝ) * n
    have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hx : x ≤ 8*(n:ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ hp]
      linarith [(show (21:ℝ) ≤ j by exact_mod_cast hj)]
    have hlo : (k:ℝ) ≤ x := by
      unfold x
      rw [div_mul_eq_mul_div,le_div_iff₀ hp]
      exact_mod_cast (Nat.div_mul_le_self (168*n) j)
    have hhi : x ≤ (k:ℝ)+1 := by
      unfold x
      rw [div_mul_eq_mul_div,div_le_iff₀ hp]
      exact_mod_cast (Nat.lt_mul_div_succ (168*n) (show 0 < j by omega) |>.le.trans_eq (Nat.mul_comm j _))
    have hkpos : (0:ℝ) ≤ k := by positivity
    have hsq : x^2 ≤ (k:ℝ)^2 + 2*x := by
      have hv := mul_le_mul (show x - k ≤ 1 by linarith) (show x + k ≤ 2*x by linarith)
        (show 0 ≤ x+k by linarith) (by norm_num)
      linarith
    have hsq' : (k:ℝ)^2 ≤ x^2 := (sq_le_sq₀ hkpos (hkpos.trans hlo)).mpr hlo
    have hb := lg_ff k
    unfold tri at hb
    have ha : x^2/2 - 20*n ≤ lg (ff k) ∧ lg (ff k) ≤ x^2/2 :=
      ⟨by linarith,by linarith⟩
    have hx' : x^2/2 = (168/(j:ℝ))^2/2 * (n:ℝ)^2 := by unfold x; ring
    rw [hx'] at ha
    rw [show block (j :: l) n = ff k * block l n by simp [k, block], Nat.cast_mul,
        lg_mul (cast_pos _) (by exact_mod_cast (positive l n).ne'),
        show cost (j :: l) = (168/(j:ℝ))^2/2 + cost l by simp [cost],List.length_cons]
    push_cast
    constructor <;> linarith only [ha,he]

/-- Either the multiplier alone pays the full cost, or it does so
    after taking the two floor carries in the weight into account. -/
def cell (P M : List ℕ) (u : ℕ) : Prop :=
  floors M u + 1 ≤ floors P u ∨
  floors M u + 1 + u/21 + u/28 ≤ floors P u + u/24 + u/24

instance (P M : List ℕ) (u : ℕ) : Decidable (cell P M u) := by unfold cell; infer_instance

structure Certificate (P M : List ℕ) : Prop where
  pos : valid P
  neg : valid M
  cover : ∀ u, 21 ≤ u → cell P M u

variable {P M : List ℕ}

def multiplier (P M : List ℕ) (n : ℕ) : ℚ := (block P n : ℚ) / block M n

theorem multiplier_pos (P M : List ℕ) (n : ℕ) : 0 < multiplier P M n :=
  div_pos (by exact_mod_cast positive P n) (by exact_mod_cast positive M n)

theorem multiplier_cost (h : Certificate P M) (n : ℕ) :
    lg (multiplier P M n) ≤ (cost P - cost M) * (n:ℝ)^2 + 20*M.length*(n:ℝ) := by
  rw [multiplier, lg_div (by exact_mod_cast (positive P n).ne') (by exact_mod_cast (positive M n).ne')]
  linarith only [(block_cost P n h.pos).2,(block_cost M n h.neg).1]


theorem covers_weight (h : Certificate P M) {n k d : ℕ} (hk : k ≤ 7*n) (hd : 0 < d)
    (hd' : d ≤ 8*n) :
    floors M (168*n/d) + (6*n/d + (8*n-k)/d + k/d + (7*n-k)/d) + 1 ≤
    floors P (168*n/d) + ((14*n-k)/d + 7*n/d) := by
  have hh := h.cover (168*n/d) ((Nat.le_div_iff_mul_le hd).mpr (by omega))
  have hscale (a b : ℕ) (ha : 0 < a) (hab : 168 = b*a) :
      168*n/d/a = b*n/d := by
    rw [Nat.div_div_eq_div_mul,hab,show b*a*n=b*n*a by ring,Nat.mul_div_mul_right _ _ ha]
  unfold cell at hh
  rw [hscale 21 8 (by decide) (by decide), hscale 28 6 (by decide) (by decide),
      hscale 24 7 (by decide) (by decide)] at hh
  have x : 7*n/d + (7*n-k)/d ≤ (14*n-k)/d := by
    rw [show 14*n-k = 7*n+(7*n-k) by omega]
    exact Nat.div_add_div_le_add_div
  have y := Nat.div_add_div_le_add_div (x := k) (y := 8*n-k) (z := d)
  rw [Nat.add_sub_of_le (show k ≤ 8*n by omega)] at y
  have a : 6*n/d + (8*n-k)/d ≤ (14*n-k)/d := by
    rw [show 14*n-k = 6*n+(8*n-k) by omega]
    exact Nat.div_add_div_le_add_div
  have b := Nat.div_add_div_le_add_div (x := k) (y := 7*n-k) (z := d)
  rw [Nat.add_sub_of_le hk] at b
  omega

theorem below (L : List ℕ) (h : valid L) {u : ℕ} (hu : u < 21) : floors L u = 0 := by
  induction L with
  | nil => simp [floors]
  | cons j l ih =>
    have hj := h j (by simp)
    rw [show floors (j :: l) u = u/j + floors l u by simp [floors],
      Nat.div_eq_of_lt (by omega), ih (fun i hi => h i (by simp [hi])), add_zero]

theorem clears (h : Certificate P M) {n k : ℕ} (hk : k ≤ 7*n) :
    block M n * bot n k * pre Nat.fib (8*n) ∣ block P n * top n k := by
  have hpre : pre Nat.fib (8*n) =
       ∏ d ∈ Ioc 0 (14*n), step Nat.fib d ^ (if d ≤ 8*n then 1 else 0 : ℕ) := by
    have he : (Ioc 0 (14*n)).filter (· ≤ 8*n) = Ioc 0 (8*n) := by
      ext i
      simp only [mem_filter, mem_Ioc]
      omega
    rw [← step_product, ← he, prod_filter]
    exact prod_congr rfl (fun d _ => by by_cases hh : d ≤ 8*n <;> simp [hh])
  unfold bot top
  rw [expansion M n h.neg, expansion P n h.pos, hpre,
      ff_steps (m := 6*n) (N := 14*n) (by omega),
      ff_steps (m := 8*n-k) (N := 14*n) (by omega),
      ff_steps (m := k) (N := 14*n) (by omega),
      ff_steps (m := 7*n-k) (N := 14*n) (by omega),
      ff_steps (m := 14*n-k) (N := 14*n) (by omega),
      ff_steps (m := 7*n) (N := 14*n) (by omega)]
  simp only [← prod_mul_distrib, ← pow_add]
  refine Finset.prod_dvd_prod_of_dvd _ _ ?_
  intro d hd
  have hd0 := (mem_Ioc.mp hd).1
  apply Nat.pow_dvd_pow
  by_cases H : d ≤ 8*n
  · rw [ite_eq_left H]
    exact covers_weight h hk hd0 H
  · have hu : 168*n/d < 21 := (Nat.div_lt_iff_lt_mul hd0).mpr (by omega)
    rw [ite_eq_right H, below M h.neg hu, Nat.div_eq_of_lt (show 6*n < d by omega),
      Nat.div_eq_of_lt (show 8*n-k < d by omega), Nat.div_eq_of_lt (show k < d by omega),
      Nat.div_eq_of_lt (show 7*n-k < d by omega)]
    exact Nat.zero_le _

theorem weighted (h : Certificate P M) {n k : ℕ} (hk : k ≤ 7*n) :
    ∃ w : ℤ, multiplier P M n * weight n k = (pre Nat.fib (8*n) : ℚ) * w := by
  obtain ⟨d,he⟩ := clears h hk
  have hd : |multiplier P M n * weight n k| = (pre Nat.fib (8*n) : ℚ) * d := by
    rw [abs_mul, abs_of_pos (multiplier_pos _ _ _), weight_abs hk, multiplier, div_mul_div_comm,
      ← Nat.cast_mul, he]
    have hb : (bot n k : ℚ) ≠ 0 := by exact_mod_cast (bot_pos _ _).ne'
    have hn : (block M n : ℚ) ≠ 0 := by exact_mod_cast (positive M n).ne'
    simp only [Nat.cast_mul]
    field_simp
  rcases le_total 0 (multiplier P M n * weight n k) with hx|hx
  · exact ⟨d,by simpa [abs_of_nonneg hx] using hd⟩
  · refine ⟨-(d:ℤ), ?_⟩
    rw [abs_of_nonpos hx] at hd
    push_cast
    rw [mul_neg, ← hd, neg_neg]

theorem integer (h : Certificate P M) (n : ℕ) :
    ∃ A B : ℤ, multiplier P M n * coeff n = A ∧ multiplier P M n * finitePart n = B := by
  unfold coeff finitePart
  rw [mul_sum, mul_sum]
  have hA : ∃ A : ℤ, ∑ k ∈ range (7*n+1), multiplier P M n * weight n k = A := by
    apply int_sum
    intro k hk
    obtain ⟨w,hw⟩ := weighted h (Nat.le_of_lt_succ (mem_range.mp hk))
    exact ⟨(pre Nat.fib (8*n) : ℤ) * w, by push_cast; exact hw⟩
  obtain ⟨A,hA⟩ := hA
  refine ⟨A,?_⟩
  simp only [hA,true_and]
  apply int_sum
  intro k hk
  obtain ⟨w,hw⟩ := weighted h (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [← mul_assoc, hw, mul_sum]
  apply int_sum
  intro j hj
  obtain ⟨hp,hle⟩ := mem_Ioc.mp hj
  obtain ⟨z,hz⟩ := pre_dvd Nat.fib hp (show j ≤ 8*n by omega)
  refine ⟨(z:ℤ)*w,?_⟩
  have hi := (Fpos hp).ne'
  rw [hz, Nat.cast_mul, ← show F j = (Nat.fib j : ℚ) from rfl]
  push_cast
  field_simp


def slope (L : List ℕ) : ℝ := (L.map (fun j => 1/(j:ℝ))).sum

theorem slope_bounds (L : List ℕ) (u : ℕ) (h : valid L) :
    slope L * u - L.length ≤ (floors L u:ℝ) ∧ (floors L u:ℝ) ≤ slope L * u := by
  induction L with
  | nil => simp [slope, floors]
  | cons j l ih =>
    have hj := h j (by simp)
    have hl := ih (fun i hi => h i (by simp [hi]))
    have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hlo : ((u/j:ℕ):ℝ) ≤ 1/(j:ℝ)*u := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hp]
      exact_mod_cast Nat.div_mul_le_self u j
    have hhi : 1/(j:ℝ)*u ≤ ((u/j:ℕ):ℝ)+1 := by
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hp]
      exact_mod_cast (Nat.lt_mul_div_succ u (show 0 < j by omega) |>.le.trans_eq (Nat.mul_comm j _))
    rw [show floors (j :: l) u = u/j + floors l u by simp [floors],
        show slope (j :: l) = 1/(j:ℝ) + slope l by simp [slope],List.length_cons]
    push_cast
    constructor <;> linarith

/-- A purely finite sufficient condition. Above N, the drift takes over. -/
theorem certify (N : ℕ) (hp : valid P) (hm : valid M)
    (hs : (P.length : ℝ) < (slope P - slope M)*N)
    (hc : ∀ u : Fin N, 21 ≤ u.val → cell P M u.val) : Certificate P M := by
  refine ⟨hp,hm,?_⟩
  intro u hu
  by_cases h : u < N
  · exact hc ⟨u,h⟩ hu
  · left
    have hd : 0 < slope P - slope M := pos_of_mul_pos_left
      ((Nat.cast_nonneg _).trans_lt hs) (Nat.cast_nonneg _)
    have hv := hs.trans_le (mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ u by exact_mod_cast (le_of_not_gt h)) hd.le)
    have : (floors M u:ℝ) < floors P u := by
      linarith only [hv,(slope_bounds P u hp).1,(slope_bounds M u hm).2]
    exact (show floors M u < floors P u by exact_mod_cast this)


theorem floors_mono (L : List ℕ) {u v : ℕ} (h : u ≤ v) : floors L u ≤ floors L v := by
  induction L with
  | nil => exact le_rfl
  | cons j l ih =>
    change u/j + floors l u ≤ v/j + floors l v
    exact Nat.add_le_add (Nat.div_le_div_right h) ih

/-- Check a whole interval at once. The left side of each comparison is
    largest at the last index, and the right side smallest at the first. -/
def test (P M : List ℕ) (N : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (N ≤ lo)
  | lo, b::bs =>
    decide (floors M b + 1 ≤ floors P lo ∨
            floors M b + 1 + b/21 + b/28 ≤ floors P lo + lo/24 + lo/24) &&
      test P M N (b+1) bs

theorem from_test {lo N : ℕ} {bs : List ℕ} (h : test P M N lo bs = true)
    {u : ℕ} (hl : lo ≤ u) (hu : u < N) : cell P M u := by
  induction bs generalizing lo with
  | nil =>
    simp [test] at h
    omega
  | cons b bs ih =>
    rw [test, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hb : u ≤ b
    · have h1 := floors_mono M hb
      have h2 := floors_mono P hl
      have h3 : u/21 ≤ b/21 := Nat.div_le_div_right hb
      have h4 : u/28 ≤ b/28 := Nat.div_le_div_right hb
      have h5 : lo/24 ≤ u/24 := Nat.div_le_div_right hl
      unfold cell
      omega
    · exact ih h.2 (by omega)

end MeasureScout.Sieve
