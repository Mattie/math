module

public import Truncate

@[expose] public section

namespace Multiplicity
open PowerSeries Filter
variable {K : Type*} [NormedField K] {r a : ℝ} {f : PowerSeries K} {k : ℕ}

def Tail (f : PowerSeries K) (r : ℝ) (k : ℕ) (a : ℝ) := ∀ i > k, weight f r i ≤ a

theorem tail_gap (hf : ConvergesOn f r) (hl : Last f r k) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Tail f r k (δ * weight f r k) := by
  have h : ∃ A, 0 < A ∧ A < weight f r k ∧ Tail f r k A := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds (half_pos hl.pos)))
    let S := (Finset.range N).filter fun i => k < i
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image S (weight f r) hs
      refine ⟨max (weight f r i) (weight f r k/2), (half_pos hl.pos).trans_le (le_max_right _ _),
        max_lt (hl.strict i (Finset.mem_filter.mp hi).2) (half_lt_self hl.pos),?_⟩
      intro j hj
      rcases lt_or_ge j N with h|h
      · exact (hm j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,hj⟩)).trans (le_max_left _ _)
      exact (hN j h).le.trans (le_max_right _ _)
    refine ⟨_,half_pos hl.pos,half_lt_self hl.pos,?_⟩
    intro i hi
    have hn : N ≤ i := by
      by_contra! H
      exact hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr H,hi⟩⟩
    exact (hN i hn).le
  obtain ⟨A,ha,hb,ht⟩ := h
  exact ⟨A / weight f r k,div_pos ha hl.pos,(div_lt_one hl.pos).mpr hb,
    by rwa [div_mul_cancel₀ _ hl.pos.ne']⟩

theorem Tail.cut (ht : Tail f r k a) (ha : 0 ≤ a) :
    Bound (f - (trunc (k+1) f : PowerSeries K)) r a := by
  intro i
  by_cases h : i < k+1
  · simpa [weight,coeff_trunc,h] using ha
  simpa [weight,coeff_trunc,h] using ht i (by omega)

theorem Tail.cut_poly (ht : Tail f r k a) (ha : 0 ≤ a) {d : ℕ} (hd : k < d) :
    Bound ((trunc d f - trunc (k+1) f : Polynomial K) : PowerSeries K) r a := by
  intro i
  rw [Polynomial.coe_sub]
  by_cases h : i < d
  · simpa only [weight,map_sub, Polynomial.coeff_coe, coeff_trunc,ite_eq_left h] using ht.cut ha i
  have h' : ¬ i < k+1 := by omega
  simpa [weight,coeff_trunc,h,h'] using ha
end Multiplicity
