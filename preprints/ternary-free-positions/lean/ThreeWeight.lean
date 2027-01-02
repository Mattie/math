module

public import FourTest

@[expose] public section

set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap.Three
open Erdos406Runs.Witness Erdos406Runs.Restart Finset Sparse

lemma support_three {a e : ℕ} (ha : 6 ≤ a) (ch : HalfChain a 6 a e)
    (hw : (onesAt a e).card=3) :
    ∃ d r : ℕ, 1 ≤ d ∧ 1 ≤ r ∧ lowBlock a e = 1+3^d+3^(d+r) := by
  have h₀ : 0 ∈ onesAt a e := by
    have h := low_unit (by omega) ch.1 ch.2.1
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega), by simpa [bit] using h⟩
  have hc : ((onesAt a e).erase 0).card=2 := by rw [card_erase_of_mem h₀,hw]
  obtain ⟨p,q,ne,h⟩ := card_eq_two.mp hc
  have hp : 0 ≠ p ∧ 0 ≠ q := by
    have t : 0 ∉ ({p,q} : Finset ℕ) := by rw [←h]; simp
    simpa using t
  have he : onesAt a e={0,p,q} := by
    rw [←h,insert_erase h₀]
  have eq : lowBlock a e=1+3^p+3^q := by
    rw [exact_marks ch,he,marks,sum_insert (by simp [hp]),sum_insert (by simp [ne]),
      sum_singleton,pow_zero,add_assoc]
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨p,q-p,by omega,by omega,by rwa [Nat.add_sub_of_le lt.le]⟩
  · exact ⟨q,p-q,by omega,by omega,by rw [Nat.add_sub_of_le lt.le]; omega⟩

lemma three_positive (limit : ℕ) :
    ∃ e > limit, HalfChain 55 6 55 e ∧ (onesAt 55 e).card=3 := by
  obtain ⟨e,hl,ch,hx⟩ := weight_three_55 limit
  have h : lowBlock 55 e = 1+3^16*marks {0,8} 3 := by
    rw [hx,marks,sum_insert (by decide),sum_singleton]
    decide
  have hv := realized_positions (b:=8) h (by decide)
    (by intro i hi; simp at hi; omega) (by decide)
  exact ⟨e,hl,ch,by rw [hv,position_count (by decide)]; decide⟩

end Erdos406Runs.Intervals.Long.Gap.Three
