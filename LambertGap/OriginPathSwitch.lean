module

public import LambertGap.OriginPathData
public import Mathlib.Data.Nat.Find
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

namespace LambertGap.Origin

noncomputable section

open scoped BigOperators

variable {ι : Type*} {b : ℕ}
variable {src dst : ι → ℕ} {f g : PathFamily ι b}

private def collisionPair (src dst : ι → ℕ) (f : PathFamily ι b) (k : ℕ)
    (p : ι × ι) : Prop :=
  p.1 ≠ p.2 ∧ Crosses src dst f p.1 k ∧ Crosses src dst f p.2 k ∧ f.2 p.1 = f.2 p.2

private theorem collision_iff :
    Collision src dst f ↔ ∃ k p, collisionPair src dst f k p := by
  constructor
  · rintro ⟨k, i, j, h⟩
    exact ⟨k, (i, j), h⟩
  · rintro ⟨k, ⟨i, j⟩, h⟩
    exact ⟨k, i, j, h⟩

private def firstCut (h : Collision src dst f) : ℕ := by
  classical
  exact Nat.find (collision_iff.mp h)

private theorem firstCut_spec (h : Collision src dst f) :
    ∃ p, collisionPair src dst f (firstCut h) p := by
  classical
  exact Nat.find_spec (collision_iff.mp h)

private theorem firstCut_le (h : Collision src dst f) {k : ℕ}
    (hk : ∃ p, collisionPair src dst f k p) : firstCut h ≤ k := by
  classical
  exact Nat.find_min' (collision_iff.mp h) hk

private theorem firstCut_eq_of_prefix (hf : Collision src dst f) (hg : Collision src dst g)
    (hpref : ∀ k ≤ firstCut hf, ∀ p,
      collisionPair src dst g k p ↔ collisionPair src dst f k p) :
    firstCut hg = firstCut hf := by
  obtain ⟨p, hp⟩ := firstCut_spec hf
  have hle := firstCut_le hg ⟨p, (hpref _ le_rfl p).2 hp⟩
  obtain ⟨q, hq⟩ := firstCut_spec hg
  exact le_antisymm hle (firstCut_le hf ⟨q, (hpref _ hle q).1 hq⟩)

private def firstPair (h : Collision src dst f) : ι × ι :=
  Classical.choose (firstCut_spec h)

private theorem choose_eq_of_pred_eq {α : Type*} {P Q : α → Prop} (h : P = Q)
    (hP : ∃ a, P a) (hQ : ∃ a, Q a) : Classical.choose hP = Classical.choose hQ := by
  subst Q
  rfl

variable [DecidableEq ι]

private def swapEnds (f : PathFamily ι b) (p : ι × ι) : PathFamily ι b :=
  (f.1 * Equiv.swap p.1 p.2, f.2)

private theorem swapEnds_left (f : PathFamily ι b) (p : ι × ι) :
    (swapEnds f p).1 p.1 = f.1 p.2 := by
  simp [swapEnds, Equiv.Perm.mul_apply]

private theorem swapEnds_right (f : PathFamily ι b) (p : ι × ι) :
    (swapEnds f p).1 p.2 = f.1 p.1 := by
  simp [swapEnds, Equiv.Perm.mul_apply]

private theorem swapEnds_other {p : ι × ι} {i : ι} (hi : i ≠ p.1) (hj : i ≠ p.2) :
    (swapEnds f p).1 i = f.1 i := by
  simp [swapEnds, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi hj]

-- Both swapped targets are beyond every cut at or before the collision cut.
private theorem crosses_swapEnds_iff {k l : ℕ} {p : ι × ι}
    (hp : collisionPair src dst f k p) (hl : l ≤ k) (i : ι) :
    Crosses src dst (swapEnds f p) i l ↔ Crosses src dst f i l := by
  have hleft := le_trans hl hp.2.1.2
  have hright := le_trans hl hp.2.2.1.2
  unfold Crosses
  by_cases hi : i = p.1
  · rw [hi, swapEnds_left]
    simp [hleft, hright]
  by_cases hj : i = p.2
  · rw [hj, swapEnds_right]
    simp [hleft, hright]
  rw [swapEnds_other hi hj]

private theorem collisionPair_swapEnds_iff {k l : ℕ} {p : ι × ι}
    (hp : collisionPair src dst f k p) (hl : l ≤ k) (q : ι × ι) :
    collisionPair src dst (swapEnds f p) l q ↔ collisionPair src dst f l q := by
  unfold collisionPair
  rw [crosses_swapEnds_iff hp hl, crosses_swapEnds_iff hp hl]
  rfl

private theorem valid_swapEnds {k : ℕ} {p : ι × ι}
    (hf : Valid src dst f) (hp : collisionPair src dst f k p) :
    Valid src dst (swapEnds f p) := by
  intro i
  by_cases hi : i = p.1
  · rw [hi, swapEnds_left]
    exact lt_of_lt_of_le hp.2.1.1 hp.2.2.1.2
  by_cases hj : i = p.2
  · rw [hj, swapEnds_right]
    exact lt_of_lt_of_le hp.2.2.1.1 hp.2.1.2
  rw [swapEnds_other hi hj]
  exact hf i

variable [Fintype ι]

omit [DecidableEq ι] in
private theorem weight_add_sources (hf : Valid src dst f) :
    weight src dst f + ∑ i, (f.2 i).val * src i = ∑ i, (f.2 i).val * dst (f.1 i) := by
  rw [weight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt (hf i))]

private theorem weight_swapEnds {k : ℕ} {p : ι × ι}
    (hf : Valid src dst f) (hp : collisionPair src dst f k p) :
    weight src dst (swapEnds f p) = weight src dst f := by
  have hmode (i : ι) : f.2 (Equiv.swap p.1 p.2 i) = f.2 i := by
    rw [Equiv.swap_apply_def]
    split_ifs with hi hj
    · rw [hi, hp.2.2.2]
    · rw [hj, hp.2.2.2]
    · rfl
  apply Nat.add_right_cancel (m := ∑ i, (f.2 i).val * src i)
  calc
    weight src dst (swapEnds f p) + ∑ i, (f.2 i).val * src i =
        ∑ i, (f.2 i).val * dst (f.1 (Equiv.swap p.1 p.2 i)) :=
      weight_add_sources (valid_swapEnds hf hp)
    _ = ∑ i, (f.2 (Equiv.swap p.1 p.2 i)).val * dst (f.1 (Equiv.swap p.1 p.2 i)) :=
      Finset.sum_congr rfl (fun i _ => by rw [hmode i])
    _ = ∑ i, (f.2 i).val * dst (f.1 i) :=
      Equiv.sum_comp (Equiv.swap p.1 p.2) (fun i => (f.2 i).val * dst (f.1 i))
    _ = weight src dst f + ∑ i, (f.2 i).val * src i := (weight_add_sources hf).symm

/-- Swapping two targets at the first collision preserves the weight and reverses the sign. -/
theorem exists_collisionInvolution (src dst : ι → ℕ) :
    ∃ switch : PathFamily ι b → PathFamily ι b,
      ∀ f, Valid src dst f → Collision src dst f →
        Valid src dst (switch f) ∧ Collision src dst (switch f) ∧
        switch (switch f) = f ∧ weight src dst (switch f) = weight src dst f ∧
        Equiv.Perm.sign (switch f).1 = -Equiv.Perm.sign f.1 := by
  classical
  refine ⟨fun f => if h : Collision src dst f then swapEnds f (firstPair h) else f, ?_⟩
  intro f hf hc
  dsimp only
  rw [dite_eq_left hc]
  let p := firstPair hc
  have hp : collisionPair src dst f (firstCut hc) p :=
    Classical.choose_spec (firstCut_spec hc)
  have hprefix : ∀ k ≤ firstCut hc, ∀ q,
      collisionPair src dst (swapEnds f p) k q ↔ collisionPair src dst f k q :=
    fun _ hk q => collisionPair_swapEnds_iff hp hk q
  have hc' : Collision src dst (swapEnds f p) :=
    collision_iff.mpr ⟨firstCut hc, p, (hprefix _ le_rfl p).2 hp⟩
  change Valid src dst (swapEnds f p) ∧ Collision src dst (swapEnds f p) ∧ _
  refine ⟨valid_swapEnds hf hp, hc', ?_, weight_swapEnds hf hp, ?_⟩
  · rw [dite_eq_left hc']
    have hk := firstCut_eq_of_prefix hc hc' hprefix
    -- The choice of pair depends only on the predicate at the first cut.
    have hp' : firstPair hc' = p := by
      unfold firstPair p
      apply choose_eq_of_pred_eq
      funext q
      rw [hk]
      exact propext (hprefix _ le_rfl q)
    rw [hp']
    change swapEnds (swapEnds f p) p = f
    simp [swapEnds]
  · change Equiv.Perm.sign (f.1 * Equiv.swap p.1 p.2) = -Equiv.Perm.sign f.1
    simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hp.1, mul_neg, mul_one]

end

end LambertGap.Origin
