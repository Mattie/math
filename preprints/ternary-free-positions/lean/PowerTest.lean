module

public import SharpBound
public import LongChains
public import SharpFamily
public import CountAdmissible
public import Spaced

@[expose] public section

/-! Exact tests on the coefficient classes of the actual normalized powers. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Erdos406Runs.Witness Erdos406Runs.Restart Paired Paired.Balanced

variable {J J' n n' l : ℕ} {c : ℤ}

lemma fewer (a : Works J n c) (hj : J' ≤ J) (hn : n' ≤ n) : Works J' n' c := by
  obtain ⟨w,y,h⟩ := a
  exact ⟨w,y,fun j h' => shorten (h j (h'.trans hj)) hn⟩

/-- Restricting the number of powers also weakens the small-remainder bound. -/
lemma earlier (a : Occurs J n c) (hj : J' ≤ J) : Occurs J' n c := by
  obtain ⟨u,p,x,e,hu,hp,ha,⟨S,q,s,lo,hi⟩,hc⟩ := a
  refine ⟨u,p,x,e,hu,hp,ha,⟨S,q,s,?_,?_⟩,fun j h => hc j (h.trans hj)⟩ <;>
    have h : (3:ℤ)^(2*J') ≤ 3^(2*J) := pow_le_pow_right₀ (by decide) (by omega)
  · by_cases hs : S < 0
    · exact lo.trans (mul_le_mul_of_nonpos_right h hs.le)
    exact le_trans (neg_nonpos.mpr (pos3i _).le) (mul_nonneg (pos3i _).le (le_of_not_gt hs))
  · by_cases hs : S < 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (pos3i _).le hs.le) (pos3i _).le
    exact (mul_le_mul_of_nonneg_right h (le_of_not_gt hs)).trans hi

/-- At width n, all rows from index n onward have the same residue. -/
lemma repeat_rows (a : Works n n c) (J : ℕ) : Works J n c := by
  obtain ⟨h,b,q,hq,rows⟩ := coordinates a
  obtain ⟨v,ev⟩ : ∃ v, b = (3:ℤ)^0*v := ⟨b,by simp⟩
  have base : CleanTo n h := background (k:=0) (b:=v) (by rwa [←ev]) (by omega) le_rfl (by omega)
  refine ⟨h+b+q,2*b+8*q,fun j _ => ?_⟩
  have hw : CleanTo n (Pattern (h+b+q) (2*b+8*q) (16*q) j) := by
    rw [expand]
    by_cases hj : j ≤ n
    · exact rows j hj
    exact clean_add (clean_add base (by omega) b) (by omega) q
  exact clean_congr hw ((hq.mul_left (cc j)).add_left _)

theorem criterion_extended (hj : 3 ≤ J) (hn : 3 ≤ n) :
    Occurs J n c ↔ Works J n c := by
  refine ⟨fun a => ?_,sufficient (by omega)⟩
  rcases le_total J n with h|h
  · exact necessary hj h a
  exact repeat_rows (necessary hn le_rfl (earlier a h)) J

/-- A residue is counted if some lift occurs, with the same cut as in Occurs. -/
def Projects (l J n : ℕ) (c : ℤ) : Prop :=
  ∃ d : ℤ, d ≡ c [ZMOD (3:ℤ)^l] ∧ Occurs J n d

/-- The exact test for all coefficient classes in a fixed window. -/
def TestsAll (l J n : ℕ) : Prop := ∀ c : ℤ, Projects l J n c ↔ Admissible l c

theorem detects (hl : 3 ≤ l) (hj : lastIndex l ≤ J) (hn : width l ≤ n) :
    TestsAll l J n := by
  have hj' : 3 ≤ J := by unfold lastIndex at hj; omega
  have hn' : 3 ≤ n := by unfold width at hn; omega
  intro c
  simp_rw [Projects,criterion_extended hj' hn']
  exact sharp_projection hj hn c

/-- Checking one finite window decides existence of a single lift for all windows. -/
theorem finite_to_all (hl : 3 ≤ l) (hj : lastIndex l ≤ J) (hn : width l ≤ n) (c : ℤ) :
    Projects l J n c ↔
      ∃ d : ℤ, d ≡ c [ZMOD (3:ℤ)^l] ∧ ∀ J n : ℕ, 0 < n → Occurs J n d :=
  (detects hl hj hn c).trans (common_lift c l).symm

theorem count_projects (hl : 3 ≤ l) (hj : lastIndex l ≤ J) (hn : width l ≤ n) :
    Nat.card {c : Fin (3^l) // Projects l J n (c.val : ℤ)} =
      (2^((l+1)/2+1)-1) * (2^(l/2+1)-1) := by
  have e : (fun c : Fin (3^l) => Projects l J n (c.val : ℤ)) =
      (fun c : Fin (3^l) => Admissible l (c.val : ℤ)) :=
    funext fun c => propext (detects hl hj hn _)
  rw [e]
  exact card_admissible l

/-- In a shorter window the same counterexample works for *any* number of powers. -/
theorem width_fails (hl : 3 ≤ l) (hn : 0 < n) (hw : n < width l) (J : ℕ) :
    Occurs J n (8*(1+(3:ℤ)^(l-1))) ∧ ¬ Admissible l (8*(1+(3:ℤ)^(l-1))) :=
  ⟨sufficient hn (fewer (sharp_family_works hl J) le_rfl (by unfold width at hw; omega)),
    sharp_family_not_admissible hl⟩

theorem width_exact (hl : 3 ≤ l) (hj : lastIndex l ≤ J) (hn : 0 < n) :
    TestsAll l J n ↔ width l ≤ n := by
  refine ⟨fun h => ?_,detects hl hj⟩
  by_contra! hw
  obtain ⟨a,b⟩ := width_fails hl hn hw J
  exact b ((h _).mp ⟨_,Int.ModEq.refl _,a⟩)

theorem diagonal (hl : 3 ≤ l) (hn : 0 < n) :
    TestsAll l n n ↔ 2*((3*l+1)/2) ≤ n := by
  constructor
  · intro h
    by_contra! hw
    obtain ⟨a,b⟩ := width_fails hl hn hw n
    exact b ((h _).mp ⟨_,Int.ModEq.refl _,a⟩)
  · intro h
    exact detects hl (by unfold lastIndex; omega) h

/-- A test at a fixed chain length, even at all widths, cannot suffice. -/
theorem no_fixed_length (J : ℕ) :
    ∃ w : List Bool, w.count true = 2 ∧
      (∀ n > 0, Occurs J n (coefficient w)) ∧
      ¬ (∀ K n : ℕ, 0 < n → Occurs K n (coefficient w)) := by
  obtain ⟨w,e,a⟩ := exists_two_ones_occurs J
  refine ⟨w,e,a,fun h => ?_⟩
  have := (paired_all w).mp h
  omega

end Erdos406Runs.Intervals.Long
