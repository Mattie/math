module

public import NoWrap

@[expose] public section

/-! The same leading correction in all rows. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

def low (U : Rows) (h j : ℕ) := (U j:ℤ) % 3^h
def top (U : Rows) (h j : ℕ) := (U j:ℤ) / 3^h
def rotated (U : Rows) (h j : ℕ) := 3*low U h j % 3^h
def leading (U : Rows) (h j : ℕ) := 3*low U h j / 3^h
def error (U : Rows) (h j : ℕ) := low U h (j+1) - rotated U h j
def diff (U : Rows) (h j : ℕ) := top U h (j+1) - 3*top U h j - leading U h j
variable {U : Rows} {h J j n : ℕ} {c S : ℤ}
lemma splitStep (U : Rows) (h j : ℕ) :
    (U (j+1):ℤ)-3*U j = error U h j + 3^h*diff U h j := by
  have a : low U h (j+1)+3^h*top U h (j+1)=U (j+1) := Int.emod_add_mul_ediv ..
  have b : low U h j+3^h*top U h j=U j := Int.emod_add_mul_ediv ..
  have e : rotated U h j+3^h*leading U h j=3*low U h j := Int.emod_add_mul_ediv ..
  unfold error diff
  linear_combination -a + 3*b + e
variable (cl : ∀ i ≤ J, CleanTo h (U i))
include cl in
lemma rotatedBound (hj : j ≤ J) : 0 ≤ rotated U h j ∧ 2*rotated U h j < 3^h := by
  have z : Word h (low U h j) := cl j hj
  have r : Word h (rotated U h j) := by
    simpa only [rotated,pow_one] using (z.shift 1).residue (show h ≤ 1+h by omega)
  exact ⟨r.nonneg,r.half⟩
include cl in
lemma leadingBit (hj : j ≤ J) :
    0 ≤ leading U h j ∧ leading U h j ≤ 1 ∧
      0 ≤ 3*low U h j - rotated U h j ∧ 3*low U h j - rotated U h j ≤ 3^h := by
  have z : Word h (low U h j) := cl j hj
  have a : 0 ≤ leading U h j := Int.ediv_nonneg (mul_nonneg (by decide) z.nonneg) (pos3i _).le
  have b : leading U h j < 2 := by
    apply (Int.ediv_lt_iff_lt_mul (pos3i h)).mpr
    linarith only [z.half,z.nonneg]
  have e : rotated U h j + 3^h*leading U h j=3*low U h j := Int.emod_add_mul_ediv ..
  have u := mul_nonneg (pos3i h).le a
  have v := mul_le_mul_of_nonneg_left (by omega : leading U h j ≤ 1) (pos3i h).le
  omega
include cl in
lemma errorBound (hj : j < J) :
    -(3:ℤ)^h < 2*error U h j ∧ 2*error U h j < 3^h := by
  have u : Word h (low U h (j+1)) := cl _ hj
  have := u.half
  have := u.nonneg
  have := rotatedBound cl hj.le
  unfold error
  omega
variable (form : Form U (2*J) h n c S)
include form in
lemma diffSteps (hj : j < J) :
    ∃ z : ℤ, error U h j + 3^h*diff U h j = error U h 0 + 3^h*diff U h 0 +
      slope j*(3^h*c+S)+3^(h+n)*z := by
  rw [←splitStep,←splitStep]
  exact shapeSteps form hj
include form in
lemma residue (hj : j < J) :
    error U h j ≡ error U h 0 + slope j*S [ZMOD (3:ℤ)^h] := by
  obtain ⟨z,hz⟩ := diffSteps form hj
  apply Int.modEq_iff_dvd.mpr
  refine ⟨diff U h j - diff U h 0 - slope j*c - 3^n*z,?_⟩
  rw [pow_add] at hz
  linear_combination -hz
variable (sm : -(3:ℤ)^h ≤ 3^(2*J)*S ∧ 3^(2*J)*S ≤ 3^h)
include form sm cl in
lemma exactError (bj : 3 ≤ J) (hj : j < J) :
    error U h j = error U h 0 + slope j*S := by
  have u : Word h (low U h 2) := cl 2 (by omega)
  have v : Word h (low U h 3) := cl 3 bj
  have positive : 0 ≤ slope j := by
    have := slopeValue j
    have := pos3i (2*j+1)
    omega
  refine noWrap (r:=low U h 1) (s:=low U h 2)
    (errorBound cl (by omega : 0 < J)) (errorBound cl (by omega : 1 < J))
    (errorBound cl (by omega : 2 < J)) (errorBound cl hj) ?_ ?_ ⟨u.nonneg,u.half⟩ ?_ ?_
    (slopeSmall sm (pos3i _) (by omega : 1 < J)) (slopeSmall sm (pos3i _) (by omega : 2 < J))
    (slopeSmall sm (pos3i _) hj) ?_ ?_ (residue form (by omega)) (residue form (by omega))
    (residue form hj)
  · have := rotatedBound cl (by omega : 0 ≤ J)
    norm_num [error]
    omega
  · have := rotatedBound cl (by omega : 1 ≤ J)
    norm_num [error]
    omega
  · have := (leadingBit cl (by omega : 1 ≤ J)).2.2
    norm_num [error]
    omega
  · have := (leadingBit cl (by omega : 2 ≤ J)).2.2
    have := v.half
    have := v.nonneg
    norm_num [error]
    omega
  · norm_num [slope]
    ring
  · rcases le_total 0 S with h|h
    · exact .inl ⟨mul_nonneg (by decide) h,mul_nonneg positive h⟩
    · exact .inr ⟨mul_nonpos_of_nonneg_of_nonpos (by decide) h,
        mul_nonpos_of_nonneg_of_nonpos positive h⟩

end Erdos406Runs.Intervals
