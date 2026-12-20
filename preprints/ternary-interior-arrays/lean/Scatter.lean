module

public import TupleSum
public import IntervalData
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Separated words may be inserted without producing any carries. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

def Gap (h x y : ℕ) := x+h ≤ y ∨ y+h ≤ x

def Spaced {α : Type} (s : Finset α) (k : α → ℕ) (h : ℕ) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Gap h (k x) (k y)

variable {α β : Type} {s : Finset α} {t : Finset β} {k : α → ℕ} {l : β → ℕ}
  {f : α → ℤ} {g : β → ℤ} {n m h a b : ℕ}

lemma Gap.symm (q : Gap h a b) : Gap h b a := Or.symm q

lemma gap_mul (ha : h ∣ a) (hb : h ∣ b) (ne : a ≠ b) : Gap h a b := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact Or.inl (by have := Nat.le_of_dvd (by omega : 0 < b-a) (Nat.dvd_sub hb ha); omega)
  · exact Or.inr (by have := Nat.le_of_dvd (by omega : 0 < a-b) (Nat.dvd_sub ha hb); omega)

lemma Spaced.less (sep : Spaced s k h) (small : m ≤ h) : Spaced s k m := by
  intro x hx y hy ne
  have := sep x hx y hy ne
  unfold Gap at *
  omega

lemma wordSum (sep : Spaced s k h) (room : ∀ x ∈ s, k x + h ≤ n)
    (hf : ∀ x ∈ s, Word h (f x)) :
    Word n (∑ x ∈ s, f x * 3^k x) := by
  classical
  induction s using Finset.strongInductionOn generalizing n with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx,hmax⟩ := s.exists_max_image k hs
      have r : Word (k x) (∑ y ∈ s.erase x, f y * 3^k y) := by
        refine ih _ (erase_ssubset hx) (fun u hu v hv => sep u
          (mem_of_mem_erase hu) v (mem_of_mem_erase hv)) ?_
          (fun u hu => hf u (mem_of_mem_erase hu))
        intro y hy
        obtain ⟨ne,hy⟩ := mem_erase.mp hy
        have := hmax y hy
        have := sep y hy x hx ne
        unfold Gap at *
        omega
      rw [← sum_erase_add _ _ hx, mul_comm (f x)]
      exact (r.join (hf x hx)).pad (room x hx)
    · simp only [not_nonempty_iff_eq_empty.mp hs, sum_empty]
      exact Word.zero _

lemma wordSum₂ (sx : Spaced s k h) (sy : Spaced t l h)
    (cross : ∀ x ∈ s, ∀ y ∈ t, Gap h (k x) (l y))
    (rx : ∀ x ∈ s, k x + h ≤ n) (ry : ∀ y ∈ t, l y + h ≤ n)
    (hf : ∀ x ∈ s, Word h (f x)) (hg : ∀ y ∈ t, Word h (g y)) :
    Word n ((∑ x ∈ s, f x * 3^k x) + ∑ y ∈ t, g y * 3^l y) := by
  have sep : Spaced (s.disjSum t) (Sum.elim k l) h := by
    intro x hx y hy ne
    cases x <;> cases y <;> simp only [inl_mem_disjSum,inr_mem_disjSum,Sum.elim_inl,
      Sum.elim_inr,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at *
    · exact sx _ hx _ hy ne
    · exact cross _ hx _ hy
    · exact (cross _ hy _ hx).symm
    · exact sy _ hx _ hy ne
  have hs := wordSum (f:=Sum.elim f g) (n:=n) sep (by
    rintro (x|y) hx
    · exact rx x (inl_mem_disjSum.mp hx)
    · exact ry y (inr_mem_disjSum.mp hx)) (by
    rintro (x|y) hx
    · exact hf x (inl_mem_disjSum.mp hx)
    · exact hg y (inr_mem_disjSum.mp hx))
  simpa only [sum_disjSum, Sum.elim_inl, Sum.elim_inr] using hs

lemma sum_high (room : ∀ x ∈ s, n ≤ k x) (f : α → ℤ) :
    (∑ x ∈ s, f x * 3^k x) ≡ 0 [ZMOD (3:ℤ)^n] := by
  apply Int.modEq_zero_iff_dvd.mpr
  exact Finset.dvd_sum fun x hx => dvd_mul_of_dvd_right (pow_dvd_pow _ (room x hx)) _

lemma word3 (j : ℕ) : Word j (aa j) := ones_word (two j)
lemma power3 (j : ℕ) : Word (j+1) ((3:ℤ)^j) := by
  simpa using (Word.one (by decide : 0 < 1)).shift j

end Erdos406Runs.Intervals
