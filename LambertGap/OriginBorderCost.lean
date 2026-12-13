module

public import LambertGap.RationalLocal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-! The maximum weighted pairing with a geometric border. -/
namespace LambertGap.Origin

open scoped BigOperators

variable {m n : ℕ}

/-- Pair the border weights in increasing order with the largest `m` labels. -/
def borderPairingCost (s : Fin n → ℕ) (hm : m ≤ n) : ℕ :=
  ∑ j : Fin m, (j.val + 1) * s ⟨n - m + j.val, by omega⟩

private theorem le_last_indices (hm : m ≤ n) (f : Fin m ↪o Fin n) (j : Fin m) :
    f j ≤ ⟨n - m + j.val, by omega⟩ := by
  have hcard : (Finset.Ioi j).card ≤ (Finset.Ioi (f j)).card :=
    Finset.card_le_card_of_injOn f
      (fun _ hi => Finset.mem_Ioi.mpr (f.strictMono (Finset.mem_Ioi.mp hi))) f.injective.injOn
  simp only [Fin.card_Ioi] at hcard
  have hj := j.isLt
  have hf := (f j).isLt
  change (f j).val ≤ n - m + j.val
  omega

/-- No injective border pairing exceeds the increasing pairing with the largest labels. -/
theorem sum_border_pairing_le (s : Fin n → ℕ) (hs : Monotone s) (hm : m ≤ n)
    (e : Fin m ↪ Fin n) :
    (∑ j : Fin m, (j.val + 1) * s (e j)) ≤ borderPairingCost s hm := by
  let S := Finset.univ.map e
  have hS : S.card = m := by simp [S]
  let sorted := S.orderEmbOfFin hS
  have hrange : Set.range e = (S : Set (Fin n)) := by
    ext i
    simp [S]
  let σ : Equiv.Perm (Fin m) := (Equiv.ofInjective e e.injective).trans
    ((Set.equivOfEq hrange).trans (S.orderIsoOfFin hS).symm.toEquiv)
  have hσ (j : Fin m) : sorted (σ j) = e j := by
    change ((S.orderIsoOfFin hS) (σ j)).val = e j
    simp [σ]
    rfl
  have hweight : Monotone (fun j : Fin m => j.val + 1) := fun _ _ hj => Nat.add_le_add_right hj _
  have hsorted : Monotone (fun j => s (sorted j)) := hs.comp sorted.monotone
  calc
    (∑ j : Fin m, (j.val + 1) * s (e j)) ≤ ∑ j : Fin m, (j.val + 1) * s (sorted j) := by
      simpa only [hσ] using (hweight.monovary hsorted).sum_mul_comp_perm_le_sum_mul (σ := σ)
    _ ≤ borderPairingCost s hm :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hs (le_last_indices hm sorted j))

/-- A Laurent monomial at the origin has order equal to its exponent. -/
theorem orderTop_rationalAtRoot_X_zpow {K : Type*} [Field K] (a : ℤ) :
    (RootLocal.rationalAtRoot (0 : K) (RatFunc.X ^ a)).orderTop = (a : WithTop ℤ) := by
  rw [map_zpow₀, RootLocal.rationalAtRoot_X, show RootLocal.base (0 : K) = PowerSeries.X by
    simp [RootLocal.base]]
  change ((HahnSeries.ofPowerSeries ℤ K PowerSeries.X) ^ a).orderTop = _
  rw [HahnSeries.ofPowerSeries_X, ← RatFunc.single_zpow, HahnSeries.orderTop_single one_ne_zero]

/-- The full product of forced border entries loses at most the pairing cost at the origin. -/
theorem orderTop_geometric_border_product {K : Type*} [Field K]
    (s : Fin n → ℕ) (hs : Monotone s) (hm : m ≤ n) (e : Fin m ↪ Fin n) :
    ((-(borderPairingCost s hm : ℤ) : ℤ) : WithTop ℤ) ≤
      (RootLocal.rationalAtRoot (0 : K)
        (∏ j : Fin m, RatFunc.X ^ (-((j.val + 1 : ℕ) : ℤ) * (s (e j) : ℤ)))).orderTop := by
  simp_rw [neg_mul, ← Nat.cast_mul, zpow_neg, zpow_natCast, ← inv_pow]
  rw [Finset.prod_pow_eq_pow_sum, inv_pow, ← zpow_natCast, ← zpow_neg,
    orderTop_rationalAtRoot_X_zpow, WithTop.coe_le_coe, neg_le_neg_iff]
  exact Int.ofNat_le.mpr (sum_border_pairing_le s hs hm e)

end LambertGap.Origin
