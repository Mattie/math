import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite inequalities and the explicit constant in the mixed-exponent argument. -/

open Finset

namespace PiMixedExponents

noncomputable section

def Q : ℝ := 27 / 25 - Real.log (5 / 3)

def gammaSq : ℝ := Real.log 4 / Q

theorem log_five_thirds_lt : Real.log (5 / 3) < 13 / 25 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : 0 < (5 / 3 : ℝ))).2
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (x := (13 / 25 : ℝ)) (by norm_num) 4)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_four_lt : Real.log 4 < 7 / 5 := by
  have h := Real.log_two_lt_d9
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

theorem Q_gt : 14 / 25 < Q := by
  unfold Q
  linarith [log_five_thirds_lt]

theorem gammaSq_pos : 0 < gammaSq :=
  div_pos (Real.log_pos (by norm_num)) (by linarith [Q_gt])

theorem explicit_margin : 4 * gammaSq < 10 ∧ (1 : ℝ) / 10 < 1 / (4 * gammaSq) := by
  have hQ : 0 < Q := by linarith [Q_gt]
  have h : 4 * gammaSq < 10 := by
    unfold gammaSq
    rw [← mul_div_assoc, div_lt_iff₀ hQ]
    linarith [log_four_lt, Q_gt]
  have hpos : 0 < 4 * gammaSq := mul_pos (by norm_num) gammaSq_pos
  exact ⟨h, (lt_div_iff₀ hpos).2 (by linarith)⟩

def mean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

def variance {n : ℕ} (x : Fin n → ℝ) : ℝ := mean (fun i => (x i - mean x)^2)

theorem variance_identity {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ) :
    variance x = mean (fun i => x i ^ 2) - (mean x)^2 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold variance mean
  have expand (a b : ℝ) : (a - b)^2 = a^2 - a * (2 * b) + b^2 := by ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem mixed_quadratic {n : ℕ} (hn : n ≠ 0) (a : ℝ) (l s : Fin n → ℝ) :
    ((mean l - (1-a)*mean s)^2 + (a*mean s)^2 -
        mean (fun i => (l i - s i)^2)) / 2 =
      a * mean s * (mean l - (1-a)*mean s) - variance (fun i => l i - s i) / 2 := by
  rw [variance_identity hn]
  have hd : mean (fun i => l i - s i) = mean l - mean s := by
    simp [mean, sum_sub_distrib, sub_div]
  rw [hd]
  ring

def transport {n : ℕ} (P : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, P i j * x j

theorem transport_mean {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hc : ∀ j, ∑ i, P i j = 1) (x : Fin n → ℝ) :
    mean (transport P x) = mean x := by
  unfold mean transport
  congr 1
  rw [sum_comm]
  simp_rw [← sum_mul, hc, one_mul]

theorem transport_mono {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hp : ∀ i j, 0 ≤ P i j) {x y : Fin n → ℝ} (h : ∀ j, x j ≤ y j) (i : Fin n) :
    transport P x i ≤ transport P y i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hp i j)

theorem transport_const {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hr : ∀ i, ∑ j, P i j = 1) (c : ℝ) (i : Fin n) :
    transport P (fun _ => c) i = c := by
  simp [transport, ← sum_mul, hr]

theorem transport_sub {n : ℕ} (P : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) (i : Fin n) :
    transport P (fun j => x j - y j) i = transport P x i - transport P y i := by
  simp [transport, mul_sub, sum_sub_distrib]

theorem transport_variance {n : ℕ} (hn : n ≠ 0) {P : Fin n → Fin n → ℝ}
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (hc : ∀ j, ∑ i, P i j = 1) (x : Fin n → ℝ) :
    variance (transport P x) ≤ variance x := by
  rw [variance_identity hn, variance_identity hn, transport_mean hc]
  apply sub_le_sub_right
  have hrow (i : Fin n) : (transport P x i)^2 ≤ transport P (fun j => (x j)^2) i := by
    exact (Even.strictConvexOn_pow (by decide : Even (2 : ℕ)) (by decide)).convexOn.map_sum_le
      (fun j _ => hp i j) (hr i) (fun j _ => Set.mem_univ (x j))
  rw [← transport_mean hc (fun j => (x j)^2)]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => hrow i) (by positivity)

theorem model_weights (h L : ℝ) (hh : 1 ≤ h) (hL : 5 / 3 ≤ L) :
    let l := min h L
    let s := 1 + max (l - 5 / 3) 0
    1 ≤ s ∧ s ≤ l ∧ l ≤ h ∧ l - s = min h (5 / 3) - 1 := by
  dsimp
  have hl : 1 ≤ min h L := le_min hh (by linarith)
  refine ⟨by linarith [le_max_right (min h L - 5/3) 0], ?_, min_le_left _ _, ?_⟩
  · rw [max_def]
    split <;> linarith
  · by_cases hsmall : h ≤ 5 / 3
    · rw [min_eq_left (hsmall.trans hL), min_eq_left hsmall, max_eq_right (by linarith)]
      ring
    · have hm : 5 / 3 ≤ min h L := le_min (le_of_not_ge hsmall) hL
      rw [min_eq_right (le_of_not_ge hsmall), max_eq_left (by linarith)]
      ring

/-- The two model lists retain their order and their means under transport.
The difference of the transported lists has no greater variance. -/
theorem mixed_transport {n : ℕ} (hn : n ≠ 0) {P : Fin n → Fin n → ℝ}
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (hc : ∀ j, ∑ i, P i j = 1) {h : Fin n → ℝ} (hh : ∀ j, 1 ≤ h j)
    {L : ℝ} (hL : 5 / 3 ≤ L) :
    let l : Fin n → ℝ := fun j => min (h j) L
    let s : Fin n → ℝ := fun j => 1 + max (l j - 5 / 3) 0
    (∀ i, 1 ≤ transport P s i ∧ transport P s i ≤ transport P l i ∧
      transport P l i ≤ transport P h i) ∧
      mean (transport P l) = mean l ∧ mean (transport P s) = mean s ∧
      variance (fun i => transport P l i - transport P s i) ≤
        variance (fun j => min (h j) (5 / 3) - 1) := by
  dsimp only
  refine ⟨?_, transport_mean hc _, transport_mean hc _, ?_⟩
  · intro i
    have hlow := transport_mono hp (fun j => (model_weights (h j) L (hh j) hL).1) i
    rw [transport_const hr 1] at hlow
    exact ⟨hlow, transport_mono hp (fun j => (model_weights (h j) L (hh j) hL).2.1) i,
      transport_mono hp (fun j => (model_weights (h j) L (hh j) hL).2.2.1) i⟩
  · simp_rw [← transport_sub]
    have hd : (fun j => min (h j) L - (1 + max (min (h j) L - 5 / 3) 0)) =
        (fun j => min (h j) (5 / 3) - 1) :=
      funext fun j => (model_weights (h j) L (hh j) hL).2.2.2
    rw [hd]
    exact transport_variance hn hp hr hc _

def modelBracket (u : ℝ) : ℝ :=
  (3 / 8) * (8 / 5 - u) * (2 - u - (5 / 8) * (8 / 5 - u)) -
    (1 + 2 * Real.log (5 / 3) - (7 / 5)^2) / 2

theorem modelBracket_exact (u : ℝ) :
    modelBracket u = Q - (3 / 5) * u + (9 / 64) * u^2 := by
  unfold modelBracket Q
  ring

/-- Finite count once the total normalized prefix bound is available. -/
theorem count_of_prefix_bound {T Γ : ℝ} {m : ℕ}
    (hΓ : 0 < Γ) (hT : 0 ≤ T) (h : T ≤ 2 * Γ * Real.sqrt (m : ℝ)) :
    T^2 / (4 * Γ^2) ≤ (m : ℝ) := by
  apply (div_le_iff₀ (by positivity)).2
  have hsq := Real.sq_sqrt (show 0 ≤ (m : ℝ) by positivity)
  have hs : T^2 ≤ (2 * Γ * Real.sqrt (m : ℝ))^2 :=
    pow_le_pow_left₀ hT h _
  calc
    T^2 ≤ (2 * Γ * Real.sqrt (m : ℝ))^2 := hs
    _ = (m : ℝ) * (4 * Γ^2) := by linear_combination (4 * Γ^2) * hsq

/-- An open interval of squared coefficients above the model threshold
still gives a strict interval-count coefficient above one tenth. -/
theorem count_margin :
    ∃ γ : ℝ, 0 < γ ∧ gammaSq < γ^2 ∧
      ∀ (T : ℝ) (m : ℕ), 0 < T →
        (T ≤ 2 * γ * Real.sqrt (m : ℝ) ∨ T^2 ≤ (m : ℝ)) →
        T^2 / 10 < (m : ℝ) := by
  have hpos := gammaSq_pos
  have hconst := explicit_margin.1
  let c : ℝ := (gammaSq + 5 / 2) / 2
  have hc1 : gammaSq < c := by dsimp [c]; linarith
  have hc2 : 4 * c < 10 := by dsimp [c]; linarith
  have hcp : 0 < c := hpos.trans hc1
  have hs := Real.sq_sqrt hcp.le
  refine ⟨Real.sqrt c, Real.sqrt_pos.2 hcp, by rwa [hs], ?_⟩
  intro T m hT h
  rcases h with hp | hp
  · have hm := count_of_prefix_bound (Real.sqrt_pos.2 hcp) hT.le hp
    rw [hs] at hm
    calc
      T^2 / 10 < T^2 / (4 * c) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) hc2
      _ ≤ (m : ℝ) := hm
  · exact (by linarith [show 0 < T^2 by positivity] : T^2 / 10 < T^2).trans_le hp

/-- Prefix domination controls the square moment for decreasing nonnegative weights. -/
theorem square_moment_le_of_prefix_le {n : ℕ} {g d : ℕ → ℝ}
    (hg : 0 ≤ g) (hanti : AntitoneOn g (Set.Iio n))
    (hp : ∀ k ≤ n, ∑ i ∈ range k, g i ≤ ∑ i ∈ range k, d i) :
    ∑ i ∈ range n, g i ^ 2 ≤ ∑ i ∈ range n, d i ^ 2 := by
  have h := Finset.sum_mul_le_sum_mul_of_sum_range_le hp hg hanti
  simp_rw [← sq] at h
  have hcs := sum_mul_sq_le_sq_mul_sq (range n) d g
  have hA : 0 ≤ ∑ i ∈ range n, g i ^ 2 := sum_nonneg fun i _ => sq_nonneg (g i)
  have hA' := hA.trans h
  have hs := pow_le_pow_left₀ hA h 2
  by_contra! hbad
  have hstrict := mul_lt_mul_of_pos_right hbad ((show 0 < ∑ i ∈ range n, g i ^ 2 from lt_of_le_of_lt (sum_nonneg fun i _ => sq_nonneg (d i)) hbad))
  exact (not_lt_of_ge (hs.trans hcs)) (by simpa [sq, mul_comm] using hstrict)

/-- Prefix sums of the square-root model telescope exactly. -/
theorem sqrt_prefix (k : ℕ) (c : ℝ) :
    ∑ i ∈ range k, c * (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i) =
      c * Real.sqrt k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Normalizing at a maximizer gives all of the square-root model prefix bounds. -/
theorem normalized_prefix {m : ℕ} {F : ℝ} (hF : 0 < F) (g : ℕ → ℝ)
    (hp : ∀ k ≤ m, ∑ i ∈ range k, g i ≤ F * Real.sqrt k)
    (heq : ∑ i ∈ range m, g i = F * Real.sqrt m) :
    (∀ k ≤ m, ∑ i ∈ range k, (2 * Real.sqrt m / F) * g i ≤
      ∑ i ∈ range k, (2 * Real.sqrt m) * (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i)) ∧
    (∑ i ∈ range m, (2 * Real.sqrt m / F) * g i = 2 * (m : ℝ)) := by
  constructor
  · intro k hk
    rw [sqrt_prefix, ← mul_sum]
    calc
      _ ≤ (2 * Real.sqrt m / F) * (F * Real.sqrt k) :=
        mul_le_mul_of_nonneg_left (hp k hk) (by positivity)
      _ = _ := by field_simp
  · rw [← mul_sum, heq]
    calc
      _ = 2 * (Real.sqrt (m : ℝ))^2 := by field_simp
      _ = _ := by rw [Real.sq_sqrt (by positivity)]

private theorem sqrt_diff_sq_le (i : ℕ) :
    (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1))^2 ≤
      1 / (4 * ((i : ℝ) + 1)) := by
  let x : ℝ := (i : ℝ) + 1
  let a := Real.sqrt (x+1)
  let b := Real.sqrt x
  have hx : 0 < x := by dsimp [x]; positivity
  have ha := Real.sq_sqrt (show 0 ≤ x+1 by positivity)
  have hb := Real.sq_sqrt hx.le
  have hba : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have he : (a+b) * (a-b) = 1 := by
    dsimp only [a, b]
    linear_combination ha - hb
  have hi : 2*b*(a-b) ≤ 1 := he ▸
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hba)
  have hnn : 0 ≤ 2*b*(a-b) := mul_nonneg (by dsimp [b]; positivity) (sub_nonneg.2 hba)
  have hs := pow_le_pow_left₀ hnn hi 2
  change (Real.sqrt ((i : ℝ) + 2) - b)^2 ≤ 1/(4*x)
  rw [show (i : ℝ) + 2 = x + 1 by dsimp [x]; ring]
  apply (le_div_iff₀ (by positivity)).2
  change (a-b)^2 * (4*x) ≤ 1
  calc
    _ = (2*b*(a-b))^2 := by rw [← hb]; dsimp only [b]; ring
    _ ≤ 1 := by simpa using hs

/-- The square-root prefix envelope gives the logarithmic square moment,
with an explicit finite remainder depending only on the two envelope constants. -/
theorem square_moment_log {n : ℕ} {A C : ℝ} {g : ℕ → ℝ}
    (hg : 0 ≤ g) (hanti : AntitoneOn g (Set.Iio (n+1)))
    (hp : ∀ k ≤ n+1, ∑ i ∈ range k, g i ≤ C + A * Real.sqrt k) :
    ∑ i ∈ range (n+1), g i ^ 2 ≤ (A+C)^2 + (A^2 / 4) * (1 + Real.log (n+1 : ℕ)) := by
  let d (i : ℕ) := A * (Real.sqrt ((i : ℝ) + 1) - Real.sqrt i) + if i = 0 then C else 0
  have hpre (k : ℕ) (hk : k ≤ n+1) :
      ∑ i ∈ range k, g i ≤ ∑ i ∈ range k, d i := by
    cases k with
    | zero => simp
    | succ k =>
      unfold d
      rw [sum_add_distrib, sqrt_prefix, Finset.sum_ite_eq']
      simp only [mem_range, Nat.zero_lt_succ, ite_true]
      linarith [hp (k+1) hk]
  refine (square_moment_le_of_prefix_le hg hanti hpre).trans ?_
  rw [Finset.sum_range_succ']
  have hzero : d 0 = A+C := by simp [d]
  rw [hzero]
  have htail : ∑ i ∈ range n, d (i+1)^2 ≤
      ∑ i ∈ range n, (A^2 / 4) * ((i : ℝ) + 1)⁻¹ := by
    refine sum_le_sum fun i _ => ?_
    simp only [d, Nat.succ_ne_zero, ite_false, add_zero, Nat.cast_succ, mul_pow]
    rw [show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring]
    calc
      _ ≤ A^2 * (1 / (4 * ((i : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (sqrt_diff_sq_le i) (sq_nonneg A)
      _ = _ := by
        have hi : (i : ℝ) + 1 ≠ 0 := by positivity
        field_simp
  have hharm : (∑ i ∈ range n, ((i : ℝ) + 1)⁻¹) ≤ 1 + Real.log (n+1 : ℕ) := by
    have hc : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ := by
      simp [harmonic, Rat.cast_sum, Nat.cast_succ]
    rw [← hc]
    cases n with
    | zero => simp
    | succ n =>
      refine (harmonic_le_one_add_log (n+1)).trans (add_le_add_right ?_ 1)
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (n+1))
  rw [← mul_sum] at htail
  linarith [mul_le_mul_of_nonneg_left hharm (show 0 ≤ A^2 / 4 by positivity)]

/-- Any coefficient strictly above the threshold can be detected at a finite cap. -/
theorem exists_cap {c : ℝ} (hc : gammaSq < c) :
    ∃ L : ℝ, 5 / 3 < L ∧ Real.log 4 < c * modelBracket (1 / L) := by
  have hcp : 0 < c := gammaSq_pos.trans hc
  have hQ : 0 < Q := by linarith [Q_gt]
  have hgap : 0 < c * Q - Real.log 4 := by
    unfold gammaSq at hc
    linarith [(div_lt_iff₀ hQ).1 hc]
  obtain ⟨L, hL⟩ := exists_gt (max (5 / 3 : ℝ) ((3 / 5 * c) / (c * Q - Real.log 4)))
  have hmin : 5 / 3 < L := (le_max_left _ _).trans_lt hL
  have hLp : 0 < L := by linarith
  have hterm : 3 / 5 * c / L < c * Q - Real.log 4 := by
    exact (div_lt_iff₀ hLp).2 (by
      have h := (div_lt_iff₀ hgap).1 ((le_max_right _ _).trans_lt hL)
      linarith)
  refine ⟨L, hmin, ?_⟩
  rw [modelBracket_exact]
  have hquad : 0 ≤ c * (9 / 64 * (1 / L)^2) := by positivity
  calc
    _ < c * Q - 3 / 5 * c / L := by linarith
    _ ≤ _ := by
      rw [show (3 / 5 * c / L : ℝ) = c * ((3 / 5) * (1 / L)) by ring]
      linarith

end

end PiMixedExponents

#print axioms PiMixedExponents.explicit_margin
#print axioms PiMixedExponents.mixed_quadratic
#print axioms PiMixedExponents.transport_variance
#print axioms PiMixedExponents.model_weights
#print axioms PiMixedExponents.mixed_transport
#print axioms PiMixedExponents.modelBracket_exact
#print axioms PiMixedExponents.count_of_prefix_bound
#print axioms PiMixedExponents.count_margin
#print axioms PiMixedExponents.square_moment_le_of_prefix_le
#print axioms PiMixedExponents.normalized_prefix
#print axioms PiMixedExponents.square_moment_log
#print axioms PiMixedExponents.exists_cap
