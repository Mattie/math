import Exponent

/-!
Adjacent boxes of monomials, with one representative per class of exponents.
-/

noncomputable section
namespace BinaryRank

open Filter
open scoped Classical

variable {F : Ultrafilter ℕ} {C E k L : ℕ}

def degree (s : ℕ → Fin E → ℕ) (L : ℕ) (α : Fin E → Fin (k+1)) (m : ℕ) :=
  ∑ i, (L - (α i).val) * s m i

def box (F : Ultrafilter ℕ) (s : ℕ → Fin E → ℕ) (L k : ℕ) : Finset (Scale F) :=
  Finset.univ.image fun α : Fin E → Fin (k+1) => level F (degree s L α)

variable {s : ℕ → Fin E → ℕ}

theorem mem_box {i : Scale F} : i ∈ box F s L k ↔
    ∃ α : Fin E → Fin (k+1), level F (degree s L α) = i := by
  simp [box]

theorem box_nonempty : (box F s L k).Nonempty :=
  ⟨_, mem_box.mpr ⟨fun _ => 0, rfl⟩⟩

theorem card_box : (box F s L k).card ≤ (k+1)^E := by
  unfold box
  exact Finset.card_image_le.trans (by simp)

theorem box_subset : box F s L k ⊆ box F s L (k+1) := by
  intro i h
  obtain ⟨α, rfl⟩ := mem_box.mp h
  exact mem_box.mpr ⟨fun i => (α i).castSucc, rfl⟩

theorem box_bound (ht : (F : Filter ℕ) ≤ atTop)
    (hs : ∀ᶠ m in F, ∀ i, s m i ≤ C*m) :
    ∀ᶠ m in F, ∀ j : box F s L k, j.val.out m ≤ (E * L * C + 1) * m := by
  refine eventually_all.mpr fun j => ?_
  obtain ⟨α, hα⟩ := mem_box.mp j.property
  obtain ⟨a,b,h⟩ := out_offset hα
  filter_upwards [h, hs, (eventually_ge_atTop b).filter_mono ht] with m hm sm bm
  have bnd : degree s L α m ≤ E * L * C * m := by
    unfold degree
    refine (Finset.sum_le_card_nsmul _ _ (L * (C*m))
      (fun i _ => Nat.mul_le_mul (Nat.sub_le _ _) (sm i))).trans ?_
    simp [Nat.mul_assoc]
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem degree_shift (hk : k < L) (α : Fin E → Fin (k+1)) (t : Fin E) :
    ∃ β : Fin E → Fin (k+1+1), ∀ m, degree s L α m = degree s L β m + s m t := by
  let β : Fin E → Fin (k+1+1) := fun i =>
    if i = t then (α i).succ else (α i).castSucc
  refine ⟨β, fun m => ?_⟩
  have hsum : s m t = ∑ i : Fin E, if i = t then s m i else 0 := by simp
  unfold degree
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hit : i = t
  · simp only [β, ite_eq_left hit, Fin.val_succ]
    have hdiff : L - (α i).val = L - ((α i).val + 1) + 1 := by
      have := (α i).isLt
      omega
    rw [hdiff, Nat.add_mul, Nat.one_mul]
  · simp [β, hit]

theorem coordinate_shift (hk : k < L) (i : box F s L k) (t : Fin E) (a : ℤ) :
    ∃ j : box F s L (k+1), ∃ r : ℚ,
      ∀ᶠ m in F, (r:ℝ) * 2^(j.val.out m) = (a:ℝ) / 2^(s m t) * 2^(i.val.out m) := by
  obtain ⟨α, hα⟩ := mem_box.mp i.property
  obtain ⟨β, hβ⟩ := degree_shift (s := s) hk α t
  let j : box F s L (k+1) := ⟨_, mem_box.mpr ⟨β, rfl⟩⟩
  obtain ⟨u,v,h⟩ := out_offset hα
  obtain ⟨w,z,g⟩ := out_offset (show level F (degree s L β) = j.val from rfl)
  refine ⟨j, (a:ℚ) * 2^(w+v) / 2^(u+z), ?_⟩
  filter_upwards [h,g] with m hm gm
  have e : w + v + j.val.out m + s m t = u + z + i.val.out m := by
    have := hβ m
    omega
  have eqpow := congrArg (fun n : ℕ => (2:ℝ)^n) e
  simp only [pow_add] at eqpow
  push_cast
  field_simp
  simp only [pow_add]
  linear_combination (a:ℝ) * eqpow

def correction (a : Fin E → ℤ) (s : ℕ → Fin E → ℕ) (m : ℕ) :=
  ∑ i, (a i:ℝ) / 2^(s m i)

theorem matrix_shift (hk : k < L) (a : Fin E → ℤ) :
    ∃ R : (box F s L k) → (box F s L (k+1)) → ℚ,
      ∀ᶠ m in F, ∀ i, ∑ j, (R i j:ℝ) * 2^(j.val.out m) =
        correction a s m * 2^(i.val.out m) := by
  have h := fun (i : box F s L k) (t : Fin E) => coordinate_shift hk i t (a t)
  choose j r hj using h
  refine ⟨fun i v => ∑ t, if v = j i t then r i t else 0, eventually_all.mpr fun i => ?_⟩
  filter_upwards [eventually_all.mpr (hj i)] with m hm
  unfold correction
  simp only [Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simpa only [apply_ite Rat.cast, Rat.cast_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hm t

end BinaryRank
