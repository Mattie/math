/- The dyadic marking, tail and optimization arguments are adapted from
Mick Darling, PiExchangeComplexity, ebcafabf (Apache-2.0). -/
import PiExchangeComplexity.Asymptotic

/-!
# Simultaneous bounds for moving lags

For every base, many pairs at distance d fail to agree and many fail to
sum to b − 1. For binary digits the latter count is exactly the number
of agreements. Both counts grow at least as F (N / d), uniformly as N / d
tends to infinity. The generic cell lemma also allows other local tests.
-/

namespace PiExchange
open Finset Real Filter

/-- If the paired digits sum to b − 1 for L steps then the two tails
sum to 1 up to an error at most b⁻ᴸ. -/
theorem complementary (b : ℕ) (hb : 2 ≤ b) (n m L : ℕ)
    (h : ∀ j, j < L → digit b (n+j) + digit b (m+j) = b - 1) :
    (b:ℝ)^L * |tailAt b n + tailAt b m - 1| ≤ 1 := by
  have e : (b:ℝ)^L * (tailAt b n + tailAt b m - 1) =
      tailAt b (n+L) + tailAt b (m+L) - 1 := by
    induction L with
    | zero => simp
    | succ L ih =>
      have digits : (digit b (n+L):ℝ) + digit b (m+L) = (b:ℝ) - 1 := by
        rw [← Nat.cast_add, h L (by omega), Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
      rw [pow_succ', mul_assoc, ih (fun j hj => h j (by omega)), mul_sub, mul_add,
        tailAt_step b hb, tailAt_step b hb, ← Nat.add_assoc, ← Nat.add_assoc]
      linarith
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^L), ← abs_mul, e, abs_le]
  have := tailAt_bounds b (n+L)
  have := tailAt_bounds b (m+L)
  constructor <;> linarith

/-- A cofactor of size at most bʳ and a sufficiently accurate approximation
mark the dyadic band. The exponent 6 uses the full upper estimate for the band. -/
theorem markOfSmallCofactor (a b j n r c : ℕ) (p : ℤ) (hb : 2 ≤ b)
    (scale : H a*r = 2^j) (hn : 2^j ≤ n) (hn' : n < 2*2^j)
    (hc : 1 ≤ c) (ht : c ≤ b^r)
    (close : (b:ℝ)^(6*r) * |((c*b^n : ℕ):ℝ)*π-p| ≤ 1) :
    Marked a b (u a) j := by
  let q := c*b^n
  have base : b^(2^j) ≤ q :=
    (Nat.pow_le_pow_right (by omega) hn).trans (Nat.le_mul_of_pos_left _ hc)
  have hr : r ≤ 2^j := scale ▸ Nat.le_mul_of_pos_left r (Hpos a)
  have top : q ≤ b^(3*2^j) := by
    calc
      q ≤ b^r*b^n := Nat.mul_le_mul_right _ ht
      _ = b^(r+n) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have bi : b ≤ b^(2^j) := Nat.le_self_pow (by positivity) _
  have hq := hb.trans (bi.trans base)
  have qp : (0:ℝ) < q := by positivity
  have hp : (0:ℝ) < H a := by exact_mod_cast Hpos a
  have up : 0 ≤ u a := by unfold u; positivity
  have br : (2:ℝ) ≤ b := by exact_mod_cast hb
  have bp : (0:ℝ) < b := by linarith
  have hbδ : (c:ℝ) ≤ (q:ℝ)^u a := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
      (show (b:ℝ)^(2^j : ℕ) ≤ q by exact_mod_cast base) up)
    rw [← scale, ← Real.rpow_natCast_mul bp.le]
    have : ((H a*r:ℕ):ℝ)*u a = r := by rw [u,Nat.cast_mul]; field_simp
    rw [this, Real.rpow_natCast]
    exact_mod_cast ht
  have big : (q:ℝ)^(u a+u a) ≤ (b:ℝ)^(6*r) := by
    refine le_trans (Real.rpow_le_rpow qp.le (show (q:ℝ) ≤ (b:ℝ)^(3*2^j : ℕ) by
      exact_mod_cast top) (add_nonneg up up)) ?_
    rw [← scale, ← Real.rpow_natCast_mul bp.le, ← Real.rpow_natCast _ (6*r)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    unfold u
    push_cast
    field_simp
    linarith
  refine .inr ⟨p,q,exceptional_of_close a b q c n p (u a) hq hc rfl hbδ ?_,base,top⟩
  exact (mul_le_mul_of_nonneg_right big (abs_nonneg _)).trans close

/-- A cell has six units for the test and one for padding. The bands
start at index a + 1 + ⌊log₂ d⌋ so one unit exceeds d. -/
theorem finitePaddedCells (ex : Exclusion) (a b N d X : ℕ) (hb : 2 ≤ b)
    (hd : 0 < d) (hx : 0 < X) (hN : X*d ≤ N) (P : ℕ → Prop) [DecidablePred P]
    (force : ∀ j n r : ℕ, H a*r = 2^j → d < r → 2^j ≤ n → n < 2*2^j → n+7*r ≤ N →
      (∀ k, k < 7*r → ¬ P (n+k)) → Marked a b (u a) j) :
    H a / 7 * (Nat.log 2 X - (a+1) - dim a*ell a) ≤
      ((range N).filter P).card := by
  classical
  let J := Nat.log 2 X
  let c := Nat.log 2 d
  let B := (range (J-(a+1))).image (fun t => (t+(a+1))+c)
  let bad := B.filter (Marked a b (u a))
  let G := B \ bad
  let S := (range N).filter P
  let r := fun j : ℕ => 2^(j-a)
  have count : J - (a+1) - dim a*ell a ≤ G.card := by
    have hu : u a ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ H a from Hpos a))
    have hu0 : 0 ≤ u a := by unfold u; positivity
    have h := markingBound ex a b hb _ hu0 hu bad (fun _ hh => (mem_filter.mp hh).2)
    have hB : B.card = J - (a+1) := by
      unfold B
      rw [card_image_of_injective _ (by
        intro x y h
        exact Nat.add_right_cancel (Nat.add_right_cancel h)), card_range]
    rw [show G = B \ bad from rfl, card_sdiff_of_subset (filter_subset ..), hB]
    exact Nat.sub_le_sub_left h _
  have good (j : ℕ) (hj : j ∈ G) : ¬ Marked a b (u a) j :=
    fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
  have bounds (j : ℕ) (hj : j ∈ G) :
      H a*r j = 2^j ∧ d < r j ∧ 2*2^j ≤ N := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_sdiff.mp hj).1
    have lt := mem_range.mp ht
    refine ⟨?_,?_,?_⟩
    · unfold H r
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).trans_le
        (Nat.pow_le_pow_right (by decide) (by unfold c; omega))
    · rw [pow_add 2 (t+(a+1)), ← mul_assoc, ← pow_succ']
      have le : t+(a+1)+1 ≤ J := by omega
      exact (Nat.mul_le_mul ((Nat.le_log_iff_pow_le (by decide) hx.ne').mp le)
        (Nat.pow_log_le_self 2 hd.ne')).trans hN
  have fit (j : ℕ) (hj : j ∈ G) : H a / 7 * (7*r j) ≤ 2^j := by
    rw [← (bounds j hj).1, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
  refine (Nat.mul_le_mul_left _ count).trans (cells N _ G S (fun j => 7*r j) fit ?_ ?_)
  · intro j hj i hi
    obtain ⟨scale,hr,hjN⟩ := bounds j hj
    have endpt := (Nat.mul_le_mul_right (7*r j) (show i+1 ≤ H a/7 from hi)).trans (fit j hj)
    rw [Nat.succ_mul] at endpt
    let n := 2^j+i*(7*r j)
    by_contra miss
    apply good j hj
    apply force j n (r j) scale hr (Nat.le_add_right _ _) (by unfold n; omega)
    · unfold n; omega
    intro k hk yes
    have inside : n+k < N := by unfold n; omega
    exact miss ⟨n+k,mem_filter.mpr ⟨mem_range.mpr inside,yes⟩,Nat.le_add_right _ _,
      by rw [Nat.succ_mul]; unfold n; omega⟩
  · intro n hn
    exact mem_range.mp (mem_filter.mp hn).1

private theorem lagCells (ex : Exclusion) (a b N d X : ℕ) (hb : 2 ≤ b)
    (hd : 0 < d) (hx : 0 < X) (hN : X*d ≤ N) (P : ℕ → Prop) [DecidablePred P]
    (force : ∀ j n r : ℕ, H a*r = 2^j → d < r → 2^j ≤ n → n < 2*2^j →
      (∀ k, k < 6*r → ¬ P (n+k)) → Marked a b (u a) j) :
    H a / 7 * (Nat.log 2 X - (a+1) - dim a*ell a) ≤
      ((range (N-d)).filter P).card := by
  refine (finitePaddedCells ex a b N d X hb hd hx hN (fun i => i < N-d ∧ P i) ?_).trans ?_
  · intro j n r scale hr hn hn' fit miss
    exact force j n r scale hr hn hn' (fun k hk h => miss k (by omega) ⟨by omega,h⟩)
  · apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2⟩

/-- Number of pairs of unequal digits in the N-digit prefix at lag d. -/
noncomputable def lagDifferent (b N d : ℕ) :=
  ((range (N-d)).filter fun n => digit b n ≠ digit b (n+d)).card

/-- Number of pairs whose digits do not sum to b − 1. -/
noncomputable def lagNoncomplement (b N d : ℕ) :=
  ((range (N-d)).filter fun n => digit b n + digit b (n+d) ≠ b-1).card

/-- Number of pairs of equal binary digits in the N-digit prefix at lag d. -/
noncomputable def lagEqual (N d : ℕ) :=
  ((range (N-d)).filter fun n => digit 2 n = digit 2 (n+d)).card

theorem binary_noncomplement (N d : ℕ) : lagNoncomplement 2 N d = lagEqual N d := by
  unfold lagNoncomplement lagEqual
  congr 1
  apply filter_congr
  intro n _
  have h : digit 2 n < 2 := Nat.mod_lt _ (by decide)
  have h' : digit 2 (n+d) < 2 := Nat.mod_lt _ (by decide)
  omega

/-- Simultaneous finite bounds in every base. Both indices are in the prefix. -/
theorem finiteLagCounts (ex : Exclusion) (a b N d X : ℕ) (hb : 2 ≤ b)
    (hd : 0 < d) (hx : 0 < X) (hN : X*d ≤ N) :
    H a / 7 * (Nat.log 2 X - (a+1) - dim a*ell a) ≤
      min (lagDifferent b N d) (lagNoncomplement b N d) := by
  have bd : 2 ≤ b^d := hb.trans (Nat.le_self_pow hd.ne' _)
  apply le_min
  · apply lagCells ex a b N d X hb hd hx hN
    intro j n r scale hr hn hn' miss
    have hh := agreement b hb (n+d) n (6*r) (by
      intro k hk
      rw [show n+d+k = n+k+d by omega]
      exact (not_not.mp (miss k hk)).symm)
    let p : ℤ := (⌊π*(b:ℝ)^(n+d)⌋₊:ℤ) - ⌊π*(b:ℝ)^n⌋₊
    apply markOfSmallCofactor a b j n r (b^d-1) p hb scale hn hn' (by omega)
      ((Nat.sub_le ..).trans (Nat.pow_le_pow_right (by omega) hr.le))
    have eq : (((b^d-1)*b^n : ℕ):ℝ)*π-p = tailAt b (n+d) - tailAt b n := by
      unfold tailAt p
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b^d)]
      push_cast
      ring
    rw [eq]
    exact hh.le
  · apply lagCells ex a b N d X hb hd hx hN
    intro j n r scale hr hn hn' miss
    have hh := complementary b hb n (n+d) (6*r) (by
      intro k hk
      rw [show n+d+k = n+k+d by omega]
      exact not_not.mp (miss k hk))
    let p : ℤ := (⌊π*(b:ℝ)^(n+d)⌋₊:ℤ) + ⌊π*(b:ℝ)^n⌋₊ + 1
    have hlt : b^d < b^r := Nat.pow_lt_pow_right (by omega) hr
    apply markOfSmallCofactor a b j n r (b^d+1) p hb scale hn hn' (by omega) hlt
    have eq : (((b^d+1)*b^n : ℕ):ℝ)*π-p = tailAt b n + tailAt b (n+d) - 1 := by
      unfold tailAt p
      push_cast
      ring
    rw [eq]
    exact hh

/-- The finite lower bound depends only on X. The same scale therefore works
for all N, d and b with X*d ≤ N. -/
theorem optimizePaddedCells :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∃ a : ℕ,
      c*F X ≤ ((H a / 7 * (Nat.log 2 X - (a+1) - dim a*ell a) : ℕ):ℝ) := by
  obtain ⟨C,c,ev⟩ := optimize 2 5 (by decide)
  refine ⟨1/(28*C),by positivity,?_⟩
  filter_upwards [ev] with X h
  obtain ⟨a,ha,cap,est⟩ := h
  refine ⟨a,?_⟩
  have big : 32 ≤ H a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have ae : a+1 ≤ ell a := by
    have h : 2^(a+1) ≤ 2^ell a := by
      rw [pow_succ']
      exact (by have := (D_large a).2; unfold H at this; omega :
        2 * 2^a ≤ 8 * D a).trans (ell_spec a)
    by_contra! lt
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge h
  have loss := ae.trans (Nat.le_mul_of_pos_left _ (dim_pos a))
  have ht : H a ≤ 14*(H a/7) := by omega
  have jt : Nat.log 2 X ≤ 2*(Nat.log 2 X-(a+1)-dim a*ell a) := by omega
  let v := H a / 7 * (Nat.log 2 X - (a+1) - dim a*ell a)
  have le : H a * Nat.log 2 X ≤ 28*v := by
    refine (Nat.mul_le_mul ht jt).trans ?_
    unfold v
    exact le_of_eq (by ring)
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  have ler : (H a:ℝ)*Nat.log 2 X ≤ 28*(v:ℝ) := by exact_mod_cast le
  change F X ≤ 28*C*(v:ℝ)
  linarith [mul_le_mul_of_nonneg_left ler c.le]

/-- Uniform in the base, the lag and the prefix length, as X grows. -/
theorem lagCounts_lower (ex : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ b N d : ℕ,
      2 ≤ b → 0 < d → X*d ≤ N →
      c * F X ≤ lagDifferent b N d ∧ c * F X ≤ lagNoncomplement b N d := by
  obtain ⟨c,hc,ev⟩ := optimizePaddedCells
  refine ⟨c,hc,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with X h hx
  obtain ⟨a,ha⟩ := h
  intro b N d hb hd hN
  obtain ⟨l,r⟩ := le_min_iff.mp (finiteLagCounts ex a b N d X hb hd hx hN)
  exact ⟨ha.trans (by exact_mod_cast l),ha.trans (by exact_mod_cast r)⟩

/-- Binary agreements and disagreements both occur at least c F(⌊N/d⌋)
times for all lags whose quotient ⌊N/d⌋ exceeds an absolute threshold. -/
theorem binary_lags (ex : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ N d : ℕ, 0 < d → X₀ ≤ N/d →
      c * F (N/d) ≤ lagEqual N d ∧ c * F (N/d) ≤ lagDifferent 2 N d := by
  obtain ⟨c,hc,ev⟩ := lagCounts_lower ex
  obtain ⟨X₀,h⟩ := eventually_atTop.mp ev
  refine ⟨c,hc,X₀,?_⟩
  intro N d hd hx
  obtain ⟨l,r⟩ := h _ hx 2 N d le_rfl hd (Nat.div_mul_le_self ..)
  exact ⟨by rw [← binary_noncomplement]; exact r,l⟩

/-- A fixed power saving in d gives a uniform lower comparison of rates.
The loss from the floor is absorbed in half the logarithmic saving. -/
theorem F_div_power (α : ℝ) (hα : α < 1) (X₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (N:ℝ)^α →
      X₀ ≤ N/d ∧ ((1-α)/2)^(3/2:ℝ) * F N ≤ F (N/d) := by
  let β := (1-α)/2
  have hβ : 0 < β := by unfold β; linarith
  have ln : Tendsto (fun N : ℕ => log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let K := max 2 (max (log 2) (log ((X₀+1:ℕ):ℝ)))
  filter_upwards [ln.eventually_ge_atTop (K/β), eventually_ge_atTop 1] with N hk hn
  have hk' : K ≤ β*log N := by
    rw [mul_comm]
    exact (div_le_iff₀ hβ).mp hk
  have np : (1:ℝ) ≤ N := by exact_mod_cast hn
  have ln0 := Real.log_nonneg np
  intro d hd h
  let X := N/d
  have dn : d ≤ N := by
    have dn' : (d:ℝ) ≤ N := calc
      _ ≤ (N:ℝ)^α := h
      _ ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le np hα.le
      _ = N := Real.rpow_one _
    exact_mod_cast dn'
  have xp : 1 ≤ X := (Nat.le_div_iff_mul_le hd).mpr (by simpa using dn)
  have nx : N ≤ 2*X*d := by
    have hnx : N < (X+1)*d :=
      (Nat.div_lt_iff_lt_mul hd).mp (show X < X+1 from Nat.lt_succ_self _)
    exact hnx.le.trans (Nat.mul_le_mul_right _ (by omega))
  have nx' : (N:ℝ) ≤ 2*(X:ℝ)*(N:ℝ)^α := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    exact_mod_cast nx
  have lx := Real.log_le_log (by linarith) nx'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity)] at lx
  have lo : β*log N ≤ log X := by
    have h2 := (le_max_left (log 2) (log ((X₀+1:ℕ):ℝ))).trans
      ((le_max_right 2 _).trans hk')
    unfold β at *
    linarith
  have big : 1 < log X := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2)
    ((le_max_left 2 _).trans (hk'.trans lo))
  have hi : log X ≤ log N := Real.log_le_log (by positivity)
    (by exact_mod_cast (Nat.div_le_self N d))
  refine ⟨?_,?_⟩
  · have low : log ((X₀+1:ℕ):ℝ) ≤ log X :=
      (le_max_right _ _).trans ((le_max_right 2 _).trans (hk'.trans lo))
    have low' := (Real.log_le_log_iff (by positivity) (by positivity)).mp low
    have : X₀+1 ≤ X := by exact_mod_cast low'
    exact (Nat.le_succ _).trans this
  · change β^(3/2:ℝ) * F N ≤ F X
    unfold F
    rw [← mul_div_assoc, ← Real.mul_rpow hβ.le ln0]
    have num := Real.rpow_le_rpow (mul_nonneg hβ.le ln0) lo (by norm_num : (0:ℝ) ≤ 3/2)
    have den := Real.log_le_log (by linarith) hi
    exact (div_le_div_of_nonneg_left (by positivity) (Real.log_pos big) den).trans
      (div_le_div_of_nonneg_right num (Real.log_pos big).le)

/-- In particular the full F(N) lower bound is uniform for 1 ≤ d ≤ N^α,
for any fixed α < 1. -/
theorem binary_lags_power (ex : Exclusion) (α : ℝ) (hα : α < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (N:ℝ)^α →
      c * F N ≤ lagEqual N d ∧ c * F N ≤ lagDifferent 2 N d := by
  obtain ⟨c,hc,X₀,h⟩ := binary_lags ex
  have β : 0 < (1-α)/2 := by linarith
  refine ⟨c*((1-α)/2)^(3/2:ℝ),by positivity,?_⟩
  filter_upwards [F_div_power α hα X₀] with N hn
  intro d hd hd'
  obtain ⟨hx,le⟩ := hn d hd hd'
  obtain ⟨l,r⟩ := h N d hd hx
  have cmp := mul_le_mul_of_nonneg_left le hc.le
  rw [mul_assoc]
  exact ⟨cmp.trans l,cmp.trans r⟩

theorem binary_lag_partition (N d : ℕ) : lagEqual N d + lagDifferent 2 N d = N-d := by
  simpa only [lagEqual, lagDifferent, card_range] using
    (card_filter_add_card_filter_not (s := range (N-d)) (fun n => digit 2 n = digit 2 (n+d)))

/-- The aperiodic signed binary correlation has a uniform gap below its
trivial absolute bound N − d. -/
theorem binary_lag_correlation (ex : Exclusion) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ N d : ℕ, 0 < d → X₀ ≤ N/d →
      |(lagEqual N d:ℝ) - lagDifferent 2 N d| ≤ ((N-d:ℕ):ℝ) - c * F (N/d) := by
  obtain ⟨c,hc,X₀,h⟩ := binary_lags ex
  refine ⟨2*c,by positivity,X₀,?_⟩
  intro N d hd hx
  obtain ⟨l,r⟩ := h N d hd hx
  have part : (lagEqual N d:ℝ) + lagDifferent 2 N d = ((N-d:ℕ):ℝ) := by
    exact_mod_cast binary_lag_partition N d
  rw [abs_le]
  constructor <;> linarith

#print axioms finitePaddedCells
#print axioms lagCounts_lower
#print axioms binary_lags
#print axioms binary_lags_power
#print axioms binary_lag_correlation

end PiExchange
