import PiExchangeComplexity.Tuples
import Mathlib.Data.Finset.Sort

namespace PiExchange
open Real Finset

private theorem spaced {k : ℕ} (f : Fin k ↪o ℕ) (i j : Fin k) (h : i ≤ j) :
    f i + (j.val - i.val) ≤ f j := by
  have gen (d l : ℕ) (hk : l < k) (eq : l = i.val+d) : f i + d ≤ f ⟨l,hk⟩ := by
    induction d generalizing l with
    | zero =>
      have he : i = ⟨l,hk⟩ := Fin.ext (by simp; omega)
      rw [Nat.add_zero,he]
    | succ d ih =>
      have le := ih (l-1) (by omega) (by omega)
      have lt := f.strictMono (show (⟨l-1, by omega⟩ : Fin k) < ⟨l,hk⟩ by
        rw [Fin.lt_def]; simp; omega)
      omega
  exact gen (j.val - i.val) j.val j.isLt (by omega)

/-- Selection in sorted order takes every ℓ-th element after the initial ℓ. -/
theorem selectSpaced (s : Finset ℕ) (m l : ℕ) (bound : m*l < s.card) :
    ∃ f : Fin m → ℕ, (∀ i, f i ∈ s) ∧ (∀ i, l ≤ f i) ∧
      ∀ j i, j < i → f j + l ≤ f i := by
  let e := s.orderEmbOfFin (show s.card = s.card from rfl)
  let k (i : Fin m) : Fin s.card := ⟨(i.val+1)*l,
    lt_of_le_of_lt (Nat.mul_le_mul_right l i.isLt) bound⟩
  refine ⟨fun i => e (k i),fun i => orderEmbOfFin_mem _ _ _,?_,?_⟩
  · intro i
    let z : Fin s.card := ⟨0,by omega⟩
    have h := spaced e z (k i) (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have h' : l ≤ (k i).val := Nat.le_mul_of_pos_left l (Nat.succ_pos _)
    change l ≤ e (k i)
    have : z.val = 0 := rfl
    omega
  · intro j i h
    have h' : (k j).val + l ≤ (k i).val := by
      simp only [k]
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right l (by omega)
    change e (k j) + l ≤ e (k i)
    have h'' := spaced e (k j) (k i) (Fin.le_iff_val_le_val.mpr (by omega))
    omega

def Marked (a b : ℕ) (δ : ℝ) (j : ℕ) : Prop :=
  j < ell a ∨ ∃ p : ℤ, ∃ q : ℕ, Exceptional a b δ p q ∧
    b ^ (2 ^ j) ≤ q ∧ q ≤ b ^ (3 * 2 ^ j)

private theorem scaleWeight {a b j q : ℕ} (hb : 2 ≤ b) (hj : ell a ≤ j)
    (lo : b ^ (2 ^ j) ≤ q) (hi : q ≤ b ^ (3 * 2 ^ j)) :
    (D a:ℝ) < weight q ∧ 2^j * log b ≤ weight q ∧ weight q ≤ 5 * 2^j * log b := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hl : 1/2 < log b := lt_of_lt_of_le
    (by linarith [Real.log_two_gt_d9]) (log_le_log (by norm_num) hb')
  have hd : (1:ℝ) ≤ D a := by
    exact_mod_cast (show 1 ≤ D a from (Hpos a).trans_le (D_large a).2)
  have hR : 8*(D a:ℝ) ≤ 2^j := by
    exact_mod_cast (ell_spec a).trans (Nat.pow_le_pow_right (by decide) hj)
  have hq : 0 < q := lt_of_lt_of_le (by positivity) lo
  have ll := log_le_log (by positivity) (show (b:ℝ)^(2^j : ℕ) ≤ q by exact_mod_cast lo)
  have hh := log_le_log (by positivity) (show (q:ℝ) ≤ (b:ℝ)^(3*2^j : ℕ) by exact_mod_cast hi)
  rw [Real.log_pow] at ll hh
  push_cast at ll hh
  have ll' := ll.trans (Nat.le_ceil _)
  have upper := Nat.ceil_lt_add_one (Real.log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ q))
  unfold weight
  have high := mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ) < 2^j)
  exact ⟨by linarith,ll',by linarith⟩

theorem markingBound (tupleExclusion : Exclusion) (a b : ℕ) (hb : 2 ≤ b) (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (s : Finset ℕ) (hs : ∀ j ∈ s, Marked a b δ j) : s.card ≤ dim a * ell a := by
  by_contra! h
  obtain ⟨f,mem,lo,gap⟩ := selectSpaced s _ _ h
  choose p q bad lower upper using fun i => (hs _ (mem i)).resolve_left (not_lt.mpr (lo i))
  have bounds (i) := scaleWeight hb (lo i) (lower i) (upper i)
  apply tupleExclusion a b hb δ hd hd' p q bad
  refine ⟨fun i => (bounds i).1,?_⟩
  intro j i ji
  have h2 : (2:ℝ)^f j * (8*D a) ≤ 2^f i := by
    exact_mod_cast (Nat.mul_le_mul_left (2^f j) (ell_spec a)).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (gap _ _ ji))
  have hl : 0 < log b := log_pos (by exact_mod_cast (show 1 < b by omega))
  have hp : (0:ℝ) < D a := by exact_mod_cast (Hpos a).trans_le (D_large a).2
  linarith [mul_le_mul_of_nonneg_left (bounds j).2.2 hp.le,
    mul_le_mul_of_nonneg_right h2 hl.le, (bounds i).2.1,
    show (0:ℝ) < 2^f j * D a * log b by positivity]

end PiExchange
