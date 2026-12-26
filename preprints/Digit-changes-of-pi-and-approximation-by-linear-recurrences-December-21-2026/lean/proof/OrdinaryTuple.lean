import OrdinaryCount
import Mathlib.Data.Finset.Sort

namespace PiClose
open Real Finset

theorem ordinary_tail_tuple {D ε : ℝ} (hp : 0 < ε) (hε₁ : ε ≤ 1)
    (hl : log 2 < ε * (ordinaryBudget D ε : ℝ)^2)
    (hc : ordinaryBudget D ε ≤ (OrdinaryTail D ε).ncard) :
    ∃ a : Fin (ordinaryBudget D ε) → ℚ,
      (∀ i, a i ∈ OrdinaryTail D ε) ∧ StrictMono (fun i => (a i).den) := by
  classical
  have hf : (OrdinaryTail D ε).Finite :=
    (ordinarySet_finite hp hε₁).subset (fun _ h => h.1)
  rw [Set.ncard_eq_toFinset_card _ hf] at hc
  obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hc
  have hm : ∀ x ∈ s, x ∈ OrdinaryTail D ε := fun x hx => hf.mem_toFinset.mp (hs hx)
  have hinj : Set.InjOn Rat.den (s : Set ℚ) := by
    intro x hx y hy h
    by_contra hne
    have hg := ordinary_gap_log hp.le (hm x hx).1 (hm y hy).1 hne h.le
    rw [← h] at hg
    have hh := mul_le_mul_of_nonneg_left (hm x hx).2 hp.le
    nlinarith
  have hd : (s.image Rat.den).card = ordinaryBudget D ε :=
    (Finset.card_image_of_injOn hinj).trans hsc
  let d := (s.image Rat.den).orderEmbOfFin hd
  have hex (i : Fin (ordinaryBudget D ε)) : ∃ q ∈ s, q.den = d i :=
    Finset.mem_image.mp ((s.image Rat.den).orderEmbOfFin_mem hd i)
  choose a ha hden using hex
  refine ⟨a, fun i => hm _ (ha i), ?_⟩
  intro i j hij
  simp only [hden]
  exact d.strictMono hij

theorem ordinary_numerator_nonzero {ε : ℝ} {x : ℚ}
    (hx : OrdinaryApprox ε x) : x.num ≠ 0 := by
  intro h
  have hzero : x = 0 := Rat.num_eq_zero.mp h
  subst x
  simp [OrdinaryApprox] at hx

end PiClose
