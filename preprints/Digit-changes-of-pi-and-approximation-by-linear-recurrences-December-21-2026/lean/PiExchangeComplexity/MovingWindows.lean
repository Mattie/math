import PiExchangeComplexity.DigitCounts
import PiExchangeComplexity.Growth
import Mathlib.Data.Set.Card

/-! Long windows at arbitrary positions. A window may cross a band boundary.
We count disjoint pairs of unequal adjacent digits inside the window. -/

namespace PiExchange
open Real Finset

/-- T disjoint pairs of unequal adjacent digits in [n,n+L). -/
def SeparatedChanges (b n L T : ℕ) : Prop :=
  ∃ f : Fin T → ℕ,
    (∀ i, n ≤ f i ∧ f i + 1 < n + L ∧ digit b (f i) ≠ digit b (f i + 1)) ∧
    (∀ i j, i < j → f i + 1 < f j)

theorem SeparatedChanges.different {b n L T : ℕ} (h : SeparatedChanges b n L T) (d : ℕ) :
    T ≤ ((Ico n (n+L)).filter fun k => digit b k ≠ d).card := by
  obtain ⟨f, good, sep⟩ := h
  let g := fun i => if digit b (f i) = d then f i + 1 else f i
  have bounds (i : Fin T) : f i ≤ g i ∧ g i ≤ f i + 1 ∧ digit b (g i) ≠ d := by
    have ne := (good i).2.2
    unfold g
    split <;> omega
  have strict : StrictMono g := by
    intro i j hij
    exact (bounds i).2.1.trans_lt ((sep i j hij).trans_le (bounds j).1)
  have inside (i : Fin T) (_ : i ∈ (univ : Finset (Fin T))) :
      g i ∈ (Ico n (n+L)).filter fun k => digit b k ≠ d :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨(good i).1.trans (bounds i).1,
      (bounds i).2.1.trans_lt (good i).2.1⟩, (bounds i).2.2⟩
  simpa using card_le_card_of_injOn g inside strict.injective.injOn

theorem SeparatedChanges.binary {n L T : ℕ} (h : SeparatedChanges 2 n L T)
    (d : ℕ) (hd : d < 2) :
    T ≤ ((Ico n (n+L)).filter fun k => digit 2 k = d).card := by
  have eq : ((Ico n (n+L)).filter fun k => digit 2 k = d) =
      ((Ico n (n+L)).filter fun k => digit 2 k ≠ 1-d) := by
    apply filter_congr
    intro k _
    have : digit 2 k < 2 := Nat.mod_lt _ (by decide)
    omega
  rw [eq]
  exact h.different (1-d)

/-- A complete cell includes both endpoints of the selected edge. -/
private theorem moving_cell (a b j n r : ℕ) (hb : 2 ≤ b)
    (hr : 0 < r) (scale : H a * r = 2^j)
    (hn : 2^j ≤ n) (hn' : n < 2 * 2^j)
    (good : ¬ Marked a b (u a) j) :
    ∃ x, n ≤ x ∧ x+1 < n + 9*r ∧ digit b x ≠ digit b (x+1) := by
  by_contra miss
  apply good
  apply mark_of_constant a b j n r hb scale hr hn hn'
  intro k hk
  by_contra hne
  exact miss ⟨n+k, by omega, by omega, hne⟩

/-- Unmarked neighbouring scales supply changes at all starts in the first scale. -/
theorem paired_window (a b j M T n L : ℕ) (hb : 2 ≤ b) (hM : 0 < M)
    (hbgt : 18*M*T ≤ H a) (hn : 2^j ≤ n) (hn' : n < 2 * 2^j)
    (hL : 2^j ≤ M*L)
    (good : ¬ Marked a b (u a) j) (next : ¬ Marked a b (u a) (j+1)) :
    SeparatedChanges b n L T := by
  have ej : ell a ≤ j := le_of_not_gt fun h => good (.inl h)
  have h : H a ≤ 2^j := (D_large a).2.trans ((by omega : D a ≤ 8*D a).trans
      ((ell_spec a).trans (Nat.pow_le_pow_right (by decide) ej)))
  have le : a ≤ j := by
    by_contra! lt
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge h
  let r := 2^(j-a)
  have rp : 0 < r := by unfold r; positivity
  have sc : H a*r = 2^j := by
    unfold r H
    rw [← pow_add, Nat.add_sub_of_le le]
  have budget : M*(T*(18*r)) ≤ 2^j := by
    rw [← sc, show M*(T*(18*r)) = (18*M*T)*r by ring]
    exact Nat.mul_le_mul_right _ hbgt
  have fit : T*(18*r) ≤ L := Nat.le_of_mul_le_mul_left (budget.trans hL) hM
  have band : T*(18*r) ≤ 2^j := (Nat.le_mul_of_pos_left _ hM).trans budget
  let start := fun i : Fin T => n + i.val * (18*r)
  have hit (i : Fin T) : ∃ x, start i ≤ x ∧ x+1 < start i + 18*r ∧
      digit b x ≠ digit b (x+1) := by
    have bound : (i.val+1)*(18*r) ≤ 2^j := (Nat.mul_le_mul_right _ i.isLt).trans band
    rw [Nat.succ_mul] at bound
    by_cases hi : start i < 2*2^j
    · obtain ⟨x, hlo, hhi, ne⟩ := moving_cell a b j (start i) r hb rp sc
        (hn.trans (Nat.le_add_right ..)) hi good
      exact ⟨x, hlo, by omega, ne⟩
    · have sc' : H a * (2*r) = 2^(j+1) := by rw [pow_succ', ← sc]; ring
      have hleft : 2^(j+1) ≤ start i := by rw [pow_succ']; omega
      have hright : start i < 2*2^(j+1) := by rw [pow_succ']; unfold start; omega
      obtain ⟨x, hlo, hhi, ne⟩ := moving_cell a b (j+1) (start i) (2*r) hb
        (by omega) sc' hleft hright next
      exact ⟨x, hlo, by omega, ne⟩
  choose f low high change using hit
  refine ⟨f, ?_, ?_⟩
  · intro i
    have endpt : (i.val+1)*(18*r) ≤ L := (Nat.mul_le_mul_right _ i.isLt).trans fit
    rw [Nat.succ_mul] at endpt
    exact ⟨(Nat.le_add_right n _).trans (low i), (high i).trans_le (by unfold start; omega),
      change i⟩
  · intro i k hik
    have ordered := Nat.mul_le_mul_right (18*r) (show i.val+1 ≤ k.val from hik)
    rw [Nat.succ_mul] at ordered
    exact (high i).trans_le ((show start i + 18*r ≤ start k by unfold start; omega).trans (low k))

/-- Some window starts in the jth dyadic band, has length at least 2^j/M,
and has fewer than T disjoint changes. There is no upper bound on its length. -/
def sparseWindows (b M T : ℕ) : Set ℕ :=
  {j | ∃ n L : ℕ, 2^j ≤ n ∧ n < 2*2^j ∧ 2^j ≤ M*L ∧ ¬ SeparatedChanges b n L T}

theorem sparseWindows_count (ex : Exclusion) (b M T : ℕ)
    (hb : 2 ≤ b) (hM : 0 < M) (hT : 0 < T) :
    (sparseWindows b M T).Finite ∧ (sparseWindows b M T).ncard ≤
      2 * (241 * 409600 * (Nat.clog 2 (18*M*T) + 6)^2 * (36*M*T)^2) := by
  classical
  let a := Nat.clog 2 (18*M*T)
  have minH : 18*M*T ≤ H a := Nat.le_pow_clog (by decide) _
  have two : 1 < 18*M*T := by
    have : 0 < M*T := by positivity
    rw [mul_assoc]
    omega
  have maxH : H a ≤ 36*M*T := by
    have hp : 0 < a := Nat.clog_pos (by decide) two
    have h : 2 ^ a.pred < 18*M*T := Nat.pow_pred_clog_lt_self (by decide) two
    calc
      H a = 2 ^ (a.pred+1) := congrArg (fun k : ℕ => 2^k) (Nat.succ_pred_eq_of_pos hp).symm
      _ = 2 ^ a.pred * 2 := pow_succ ..
      _ ≤ 18*M*T * 2 := Nat.mul_le_mul_right _ h.le
      _ = 36*M*T := by ring
  have hu : u a ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ H a from Hpos a))
  have hu0 : 0 ≤ u a := by unfold u; positivity
  let bad : Set ℕ := {j | Marked a b (u a) j}
  have fin : bad.Finite := by
    by_contra hi
    obtain ⟨S, hS, hc⟩ := Set.Infinite.exists_subset_card_eq hi (dim a * ell a + 1)
    have h := markingBound ex a b hb _ hu0 hu S (fun _ hj => hS hj)
    omega
  let A := fin.toFinset
  let B := A ∪ A.image Nat.pred
  have sub : sparseWindows b M T ⊆ ↑B := by
    rintro j ⟨n, L, hn, hn', hL, miss⟩
    apply mem_union.mpr
    by_cases hj : Marked a b (u a) j
    · exact Or.inl (fin.mem_toFinset.mpr hj)
    have hj' : Marked a b (u a) (j+1) := by
      by_contra h
      exact miss (paired_window a b j M T n L hb hM minH hn hn' hL hj h)
    exact Or.inr (mem_image.mpr ⟨j+1, fin.mem_toFinset.mpr hj', Nat.pred_succ j⟩)
  have cap : A.card ≤ dim a * ell a :=
    markingBound ex a b hb _ hu0 hu A (fun _ hj => fin.mem_toFinset.mp hj)
  refine ⟨B.finite_toSet.subset sub, ?_⟩
  calc
    _ ≤ (B : Set ℕ).ncard := Set.ncard_le_ncard sub B.finite_toSet
    _ = B.card := Set.ncard_coe_finset B
    _ ≤ A.card + A.card := (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    _ ≤ 2 * (dim a * ell a) := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ ((loss_bound a).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left maxH 2)))

/-- The same exceptional set works for every start and length and for either bit. -/
theorem binary_windows (ex : Exclusion) (M T : ℕ) (hM : 0 < M) (hT : 0 < T) :
    ∃ E : Finset ℕ,
      E.card ≤ 2 * (241 * 409600 * (Nat.clog 2 (18*M*T) + 6)^2 * (36*M*T)^2) ∧
      ∀ j ∉ E, ∀ n L : ℕ, 2^j ≤ n → n < 2*2^j → 2^j ≤ M*L →
        ∀ d : ℕ, d < 2 → T ≤ ((Ico n (n+L)).filter fun k => digit 2 k = d).card := by
  obtain ⟨fin, cap⟩ := sparseWindows_count ex 2 M T le_rfl hM hT
  rw [Set.ncard_eq_toFinset_card _ fin] at cap
  refine ⟨fin.toFinset, cap, ?_⟩
  intro j hj n L hn hn' hL d hd
  have pair : SeparatedChanges 2 n L T := by
    by_contra miss
    exact hj (fin.mem_toFinset.mpr ⟨n,L,hn,hn',hL,miss⟩)
  exact pair.binary d hd

end PiExchange
