import Mathlib.Algebra.Order.Floor.Semifield
import PiExchangeComplexity.Marking


namespace PiExchange
open Finset Real

noncomputable def digit (b n : ℕ) := ⌊π * (b:ℝ)^(n+1)⌋₊ % b

noncomputable def changes (b N : ℕ) :=
  ((range (N-1)).filter fun n => digit b n ≠ digit b (n+1)).card

noncomputable def different (b N d : ℕ) :=
  ((range N).filter fun n => digit b n ≠ d).card

theorem different_lower (b N d : ℕ) : changes b N ≤ 2*different b N d := by
  let S := (range N).filter fun n => digit b n ≠ d
  have sub : ((range (N-1)).filter fun n => digit b n ≠ digit b (n+1)) ⊆
      S ∪ S.image (fun n => n-1) := by
    intro n hn
    obtain ⟨hl,hh⟩ := mem_filter.mp hn
    have := mem_range.mp hl
    by_cases h : digit b n = d
    · exact mem_union_right _ (mem_image.mpr ⟨n+1,
        mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [h] at hh; exact Ne.symm hh⟩,
        Nat.add_sub_cancel ..⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _))

noncomputable def tailAt (b n : ℕ) : ℝ :=
  π * (b:ℝ)^n - ⌊π * (b:ℝ)^n⌋₊

theorem tailAt_bounds (b n : ℕ) : 0 ≤ tailAt b n ∧ tailAt b n < 1 := by
  unfold tailAt
  exact ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)), by linarith [Nat.lt_floor_add_one (π*(b:ℝ)^n)]⟩

-- One-digit recurrence from SameBase/Digits.lean, isolated from the determinant imports.
private theorem stepFloor (x : ℝ) (g : ℕ) (hg : 0 < g) (k : ℕ) :
    ⌊x * (g : ℝ) ^ (k + 1)⌋₊ =
      g * ⌊x * (g : ℝ) ^ k⌋₊ + ⌊x * (g : ℝ) ^ (k + 1)⌋₊ % g := by
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hdiv : ⌊x * (g : ℝ) ^ (k + 1)⌋₊ / g = ⌊x * (g : ℝ) ^ k⌋₊ := by
    rw [← Nat.floor_div_natCast]
    congr 1
    field_simp
    ring
  rw [← hdiv]
  exact (Nat.div_add_mod _ _).symm

theorem tailAt_step (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (b:ℝ)*tailAt b n = tailAt b (n+1) + digit b n := by
  unfold tailAt digit
  have eq := congrArg (Nat.cast : ℕ → ℝ)
    (stepFloor π b (by omega) n)
  rw [Nat.cast_add, Nat.cast_mul] at eq
  rw [eq]
  ring

theorem agreement (b : ℕ) (hb : 2 ≤ b) (n m L : ℕ)
    (h : ∀ j, j < L → digit b (n+j) = digit b (m+j)) :
    (b:ℝ)^L * |tailAt b n - tailAt b m| < 1 := by
  have e : (b:ℝ)^L * (tailAt b n - tailAt b m) =
      tailAt b (n+L) - tailAt b (m+L) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [pow_succ', mul_assoc, ih (fun j hj => h j (by omega)),mul_sub,
        tailAt_step b hb,tailAt_step b hb,h L (by omega)]
      rw [← Nat.add_assoc,← Nat.add_assoc]
      ring
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^L), ← abs_mul,e,abs_lt]
  have := tailAt_bounds b (n+L)
  have := tailAt_bounds b (m+L)
  constructor <;> linarith

theorem exceptional_of_close (a b q c n : ℕ) (p : ℤ) (δ : ℝ)
    (hq : 2 ≤ q) (hc : 1 ≤ c) (eq : q = c*b^n) (hδ : (c:ℝ) ≤ (q:ℝ)^δ)
    (e : (q:ℝ)^(δ+u a)*|(q:ℝ)*π - p| ≤ 1) :
    Exceptional a b δ p q := by
  have qp : (0:ℝ) < q := by positivity
  refine ⟨hq,⟨c,n,hc,eq,hδ⟩,?_⟩
  rw [Real.rpow_neg qp.le, show 1+δ+u a = 1+(δ+u a) by ring,
    Real.rpow_add qp,Real.rpow_one, ← one_div, le_div_iff₀ (by positivity)]
  have he : |(q:ℝ)*π-p| = (q:ℝ)*|π-p/q| := by
    rw [show (q:ℝ)*π-p = (q:ℝ)*(π-p/q) by field_simp, abs_mul, abs_of_pos qp]
  rw [he] at e
  linarith

theorem mark_of_constant (a b j n r : ℕ) (hb : 2 ≤ b)
    (scale : H a*r = 2^j) (hr : 1 ≤ r)
    (hn : 2^j ≤ n) (hn' : n < 2*2^j)
    (same : ∀ k, k < 8*r → digit b (n+k) = digit b (n+k+1)) :
    Marked a b (u a) j := by
  let q := (b-1)*b^n
  have base : b^(2^j) ≤ q :=
    (Nat.pow_le_pow_right (by omega) hn).trans (Nat.le_mul_of_pos_left _ (by omega))
  have top : q ≤ b^(3*2^j) := by
    calc
      q ≤ b*b^n := Nat.mul_le_mul_right _ (by omega)
      _ = b^(n+1) := (pow_succ' ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have bi : b ≤ b^(2^j) := Nat.le_self_pow (by positivity) _
  have hq := hb.trans (bi.trans base)
  have qp : (0:ℝ) < q := by positivity
  have hp : (0:ℝ) < H a := by exact_mod_cast Hpos a
  have up : 0 ≤ u a := by unfold u; positivity
  have br : (2:ℝ) ≤ b := by exact_mod_cast hb
  have bp : (0:ℝ) < b := by linarith
  have hbδ : ((b-1:ℕ):ℝ) ≤ (q:ℝ)^u a := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
      (show (b:ℝ)^(2^j : ℕ) ≤ q by exact_mod_cast base) up)
    rw [← scale, ← Real.rpow_natCast_mul bp.le]
    have : ((H a*r:ℕ):ℝ)*u a = r := by rw [u,Nat.cast_mul]; field_simp
    rw [this,Real.rpow_natCast]
    exact_mod_cast (Nat.sub_le b 1).trans (Nat.le_self_pow (by omega : r ≠ 0) _)
  have big : (q:ℝ)^(u a+u a) ≤ (b:ℝ)^(8*r) := by
    refine le_trans (Real.rpow_le_rpow qp.le (show (q:ℝ) ≤ (b:ℝ)^(3*2^j : ℕ) by
      exact_mod_cast top) (add_nonneg up up)) ?_
    rw [← scale, ← Real.rpow_natCast_mul bp.le, ← Real.rpow_natCast _ (8*r)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    unfold u
    push_cast
    field_simp
    linarith
  let p : ℤ := (⌊π*(b:ℝ)^(n+1)⌋₊:ℤ) - ⌊π*(b:ℝ)^n⌋₊
  have hh := agreement b hb n (n+1) (8*r)
    (fun k hk => (same k hk).trans (by rw [show n+k+1=n+1+k by omega]))
  have he : |(q:ℝ)*π-p| = |tailAt b n - tailAt b (n+1)| := by
    rw [abs_sub_comm (tailAt b n)]
    congr 1
    unfold q p tailAt
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ b)]
    push_cast
    ring
  refine .inr ⟨p,q,exceptional_of_close a b q (b-1) n p (u a) hq (by omega) rfl hbδ ?_,base,top⟩
  rw [he]
  exact (mul_le_mul_of_nonneg_right big (abs_nonneg _)).trans hh.le

end PiExchange

namespace PiExchange
open Finset Real

/-- A witness in each of k disjoint cells in every good dyadic band. -/
theorem cells (N k : ℕ) (good S : Finset ℕ) (L : ℕ → ℕ)
    (fit : ∀ j ∈ good, k * L j ≤ 2^j)
    (win : ∀ j ∈ good, ∀ i < k, ∃ n ∈ S,
      2^j+i*L j ≤ n ∧ n < 2^j+(i+1)*L j)
    (_inside : ∀ n ∈ S, n < N) : k * good.card ≤ S.card := by
  let T := range k ×ˢ good
  have hit (t : ℕ × ℕ) (h : t ∈ T) : ∃ n ∈ S,
      2^t.2+t.1*L t.2 ≤ n ∧ n < 2^t.2+(t.1+1)*L t.2 :=
    win _ (mem_product.mp h).2 _ (mem_range.mp (mem_product.mp h).1)
  choose! f fs fl fu using hit
  have dis (s t : ℕ × ℕ) (hs : s ∈ T) (_ht : t ∈ T)
      (h : s.2 < t.2 ∨ (s.2=t.2 ∧ s.1<t.1)) : f s < f t := by
    have hu := fu s hs
    have hl := fl t _ht
    rcases h with h|⟨h,i⟩
    · have hi := mem_range.mp (mem_product.mp hs).1
      have hk := (Nat.mul_le_mul_right (L s.2) hi).trans (fit _ (mem_product.mp hs).2)
      change (s.1 + 1)*L s.2 ≤ 2^s.2 at hk
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show s.2+1 ≤ t.2 from h)
      rw [pow_succ] at hh
      omega
    · rw [h] at hu
      have := Nat.mul_le_mul_right (L t.2) (show s.1+1 ≤ t.1 from i)
      omega
  have inj : Set.InjOn f T := by
    intro s hs t ht e
    have d := mt (dis s t hs ht) (not_lt.mpr e.ge)
    have d' := mt (dis t s ht hs) (not_lt.mpr e.le)
    exact Prod.ext (by omega) (by omega)
  have h := card_le_card_of_injOn f (fun i hi => fs i hi) inj
  simpa [T] using h

theorem finiteChanges (tupleExclusion : Exclusion) (a b N : ℕ) (hb : 2 ≤ b) (_ha : 32 ≤ H a) (hN : 1 ≤ N) :
    H a / 9 * (Nat.log 2 N - dim a * ell a) ≤ changes b N := by
  classical
  have hp : (0:ℝ) < H a := by exact_mod_cast Hpos a
  have hu : u a ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ H a from Hpos a))
  have hu0 : 0 ≤ u a := by unfold u; positivity
  let J := Nat.log 2 N
  let bad := (range J).filter (Marked a b (u a))
  let G := range J \ bad
  let S := (range (N-1)).filter (fun i => digit b i ≠ digit b (i+1))
  let r := fun j : ℕ => 2^(j-a)
  have count : J - dim a*ell a ≤ G.card := by
    have h := markingBound tupleExclusion a b hb _ hu0 hu bad (fun _ hh => (mem_filter.mp hh).2)
    rw [show G = range J \ bad from rfl, card_sdiff_of_subset (filter_subset ..), card_range]
    exact Nat.sub_le_sub_left h J
  have good (j : ℕ) (hj : j ∈ G) : ¬ Marked a b (u a) j :=
    fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
  have sc (j : ℕ) (hj : j ∈ G) : H a*r j = 2^j := by
    have ej : ell a ≤ j := le_of_not_gt fun h => good j hj (.inl h)
    have h : H a ≤ 2^j := (D_large a).2.trans ((by omega : D a ≤ 8*D a).trans
      ((ell_spec a).trans (Nat.pow_le_pow_right (by decide) ej)))
    have le : a ≤ j := by
      by_contra! lt
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge h
    unfold r H
    rw [← pow_add,Nat.add_sub_of_le le]
  have fit (j : ℕ) (hj : j ∈ G) : H a / 9 * (8*r j) ≤ 2^j := by
    rw [← sc j hj, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  refine (Nat.mul_le_mul_left _ count).trans (cells N _ G S (fun j => 8*r j) fit ?_ ?_)
  · intro j hj i hi
    have lt := mem_range.mp (mem_sdiff.mp hj).1
    have hjN : 2*2^j ≤ N := by
      rw [← pow_succ']
      exact (Nat.le_log_iff_pow_le (by decide) (by omega : N ≠ 0)).mp lt
    have rp : 0 < r j := by unfold r; positivity
    have endpt : (i+1)*(8*r j) < 2^j := by
      rw [← sc j hj, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) rp
    rw [Nat.succ_mul] at endpt
    let n := 2^j+i*(8*r j)
    have nn : 2^j ≤ n := Nat.le_add_right _ _
    have nn' : n < 2*2^j := by unfold n; omega
    by_contra miss
    apply good j hj
    apply mark_of_constant a b j n (r j) hb (sc j hj) rp nn nn'
    intro k hk
    by_contra ne
    have inside : n+k < N-1 := by unfold n; omega
    apply miss
    exact ⟨n+k,mem_filter.mpr ⟨mem_range.mpr inside,ne⟩,Nat.le_add_right _ _,
      by rw [Nat.succ_mul]; unfold n; omega⟩
  · intro n hn
    exact lt_of_lt_of_le (mem_range.mp (mem_filter.mp hn).1) (Nat.sub_le ..)

end PiExchange
