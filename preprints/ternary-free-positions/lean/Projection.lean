module

public import Strip
public import TargetDigits
public import SignRule

@[expose] public section

/-! The set of prefixes of coefficients that occur in long clean chains. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Erdos406Runs.Witness Paired.Balanced

variable {n l J : ℕ} {c q : ℤ}

/-- A condition on a residue class. The sign of a nonzero balanced digit of
c/16 depends only on its position modulo two. -/
def Admissible (l : ℕ) (c : ℤ) : Prop :=
  ∃ q : ℤ, 16*q ≡ c [ZMOD (3:ℤ)^l] ∧ SignRule l q

lemma expand (h b q : ℤ) (j : ℕ) :
    Pattern (h+b+q) (2*b+8*q) (16*q) j = h + 3^j*b + 3^(2*j)*q := by
  rw [Pattern, mul_comm 2 j, pow_mul, ←two]
  linear_combination 4*q * four j

lemma coordinates (a : Works J n c) :
    ∃ h b q : ℤ, 16*q ≡ c [ZMOD (3:ℤ)^n] ∧ Rows J n h b q := by
  obtain ⟨w,y,rows⟩ := a
  obtain ⟨v,_,_,hv⟩ := inverseEight c n
  obtain ⟨q,_,_,hq⟩ := inverseTwo v n
  have hq' : 16*q ≡ c [ZMOD (3:ℤ)^n] := by
    rw [show 16*q = 8*(2*q) by ring]
    exact (hq.mul_left 8).trans hv
  obtain ⟨b,_,_,hb⟩ := inverseTwo (y-8*q) n
  have hb' : 2*b+8*q ≡ y [ZMOD (3:ℤ)^n] := by
    simpa only [sub_add_cancel] using hb.add_right (8*q)
  refine ⟨w-b-q,b,q,hq',fun j hj => ?_⟩
  rw [← expand, show w-b-q+b+q=w by ring, Pattern]
  apply clean_congr (rows j hj)
  exact ((hb'.symm.mul_left (aa j)).add_left w).add (hq'.symm.mul_left (cc j))

lemma necessary_prefix (a : Works J n c) (hj : 3*l+1 ≤ J) (hn : 4*l ≤ n) :
    Admissible l c := by
  obtain ⟨h,b,q,e,rows⟩ := coordinates a
  exact ⟨q,e.of_dvd (pow_dvd_pow _ (by omega : l ≤ n)),
    pure_iff.mp (remove_linear rows hj hn)⟩

lemma work_at_width (a : Admissible n c) (J : ℕ) : Works J n c := by
  obtain ⟨q,e,hs⟩ := a
  obtain ⟨h,hw⟩ := pure_iff.mpr hs
  refine ⟨h+0+q,2*0+8*q, fun j _ => ?_⟩
  have ht : CleanTo n (Pattern (h+0+q) (2*0+8*q) (16*q) j) := by
    rw [expand, mul_zero, add_zero]
    exact hw j
  apply clean_congr ht
  exact (e.mul_left (cc j)).add_left _

lemma zero_extend (a : Admissible l c) :
    ∃ d : ℤ, d ≡ c [ZMOD (3:ℤ)^l] ∧ ∀ n : ℕ, Admissible n d := by
  obtain ⟨q,e,hq⟩ := a
  let f := fun i => if i < l then sdigit q i else 0
  let z := pack l (sdigit q)
  have hz : ∀ i, sdigit z i = f i := by
    intro i
    have hb (t : ℕ) (_ : t < l) : -1 ≤ sdigit q t ∧ sdigit q t ≤ 1 := low_bounds _
    by_cases hi : i < l
    · simp only [f, ite_eq_left hi]
      exact sdigit_pack hb hi
    · simp only [f, ite_eq_right hi]
      suffices a : ∀ (m : ℕ) (g : ℕ → ℤ), (∀ r < m, -1 ≤ g r ∧ g r ≤ 1) →
          ∀ r, m ≤ r → sdigit (pack m g) r = 0 from a l (sdigit q) hb i (by omega)
      intro m
      induction m with
      | zero =>
        intro g _ r _
        simp only [pack]
        induction r with
        | zero => rfl
        | succ r hr => simpa only [sdigit,tail,show next 0=0 by decide] using hr (by omega)
      | succ m ih =>
        rintro g h (_|r) hr
        · omega
        rw [pack,sdigit,tail,next_add,next_of_signed (h 0 (by omega)),zero_add]
        exact ih (fun i => g (i+1)) (fun t ht => h _ (by omega)) r (by omega)
  refine ⟨16*z, ((pack_sdigit_modEq q l).mul_left 16).trans e, fun n => ⟨z,Int.ModEq.refl _,?_⟩⟩
  intro i _ j _ hp
  rw [hz,hz]
  unfold f
  split <;> split
  · exact hq i (by omega) j (by omega) hp
  all_goals simp

/-- The same lift d works at all widths and all row counts. -/
theorem works_projection (hj : 3*l+1 ≤ J) (hn : 4*l ≤ n) (c : ℤ) :
    (∃ d : ℤ, d ≡ c [ZMOD (3:ℤ)^l] ∧ Works J n d) ↔ Admissible l c := by
  constructor
  · rintro ⟨d,e,a⟩
    obtain ⟨q,r,hq⟩ := necessary_prefix a hj hn
    exact ⟨q,r.trans e,hq⟩
  · intro a
    obtain ⟨d,e,h⟩ := zero_extend a
    exact ⟨d,e,work_at_width (h n) J⟩

end Erdos406Runs.Intervals.Long
