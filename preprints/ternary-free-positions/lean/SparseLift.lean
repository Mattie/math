module

public import TopGap

@[expose] public section

/-! Prescribe an entire set of ones. The same translated square occurs in the
second and third blocks. An ordinary Sidon set, scaled by J+1, separates it. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Erdos406Runs.FirstZeroLow GapExample Finset

namespace Sparse

variable {J j a b d : ℕ} {S : Finset ℕ} {W M : ℤ}

/-- Width may shrink at the last diagonal pair. -/
lemma sumFit {α : Type} {s : Finset α} {k : α → ℕ} {h n : ℕ} {f : α → ℤ}
    (sep : Spaced s k h) (room : ∀ x ∈ s, k x ≤ n)
    (hf : ∀ x ∈ s, Word (min h (n-k x)) (f x)) :
    Word n (∑ x ∈ s, f x * 3^k x) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨x,hx,hmax⟩ := s.exists_max_image k hs
    have r : Word (k x) (∑ y ∈ s.erase x, f y * 3^k y) := by
      refine wordSum (h:=h) (fun u hu v hv => sep u
        (mem_of_mem_erase hu) v (mem_of_mem_erase hv)) ?_ ?_
      · intro y hy
        obtain ⟨ne,hy⟩ := mem_erase.mp hy
        have := hmax y hy
        have := sep y hy x hx ne
        unfold Erdos406Runs.Intervals.Gap at *
        omega
      · intro y hy
        exact (hf y (mem_of_mem_erase hy)).pad (min_le_left ..)
    rw [← sum_erase_add _ _ hx, mul_comm (f x)]
    have := room x hx
    exact (r.join (hf x hx)).pad (by omega)
  · simp only [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact Word.zero _

structure Separated (J b : ℕ) (S : Finset ℕ) : Prop where
  small : ∀ i ∈ S, i ≤ b
  single : Spaced S id (J+1)
  double : Spaced (pairs S) pairIndex (J+1)

lemma one_sum (hs : Separated J b S) : Word (b+1) (marks S 3) := by
  simpa only [marks,id_eq,one_mul] using
    wordSum (n:=b+1) (f:=fun _ => 1) (hs.single.less (by omega : 1 ≤ J+1))
      (fun i hi => Nat.succ_le_succ (hs.small i hi)) (fun _ _ => Word.one (by decide))

lemma repeat_sum (hs : Separated J b S) (hj : j ≤ J) :
    Word (b+J) (aa j*marks S 3) := by
  simpa only [marks,id_eq,mul_sum] using
    wordSum (n:=b+J) (f:=fun _ => aa j) (hs.single.less (by omega : J ≤ J+1))
      (fun i hi => Nat.add_le_add_right (hs.small i hi) J) (fun _ _ => (word3 j).pad hj)

lemma double_sum (hs : Separated J b S) (hj : j ≤ J) :
    Word (2*b+J) (off S 3 + aa j*(marks S 3)^2) := by
  have h := sumFit (f:=Layout.sqCoeff j) (n:=2*b+J) hs.double (by
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := inPair hp
    have := hs.small _ h₁
    have := hs.small _ h₂
    unfold pairIndex
    omega) (by
    intro p hp
    obtain ⟨h₁,h₂,hle⟩ := inPair hp
    have := hs.small _ h₁
    have := hs.small _ h₂
    unfold pairIndex
    by_cases he : p.1=p.2
    · simp only [Layout.sqCoeff,pairMult,ite_eq_left he,mul_one,zero_add]
      exact (word3 j).pad (by omega)
    · have h : Layout.sqCoeff j p = (3:ℤ)^j := by
        simp only [Layout.sqCoeff,pairMult,ite_eq_right he]
        rw [← two]
        ring
      rw [h]
      exact (power3 j).pad (by omega))
  simp only [Layout.sqCoeff,add_mul,sum_add_distrib,mul_assoc,←mul_sum] at h
  rw [marksSq,off]
  exact h

def lowPart (d : ℕ) (W : ℤ) := 1+3^d*W
def middlePart (d : ℕ) (W M : ℤ) := 3^d*W+3^(2*d)*M
def highPart (d : ℕ) (M : ℤ) := 3^(2*d+1)*M

lemma square_expr (j d : ℕ) (W M : ℤ) :
    middlePart d W M + aa j*(lowPart d W)^2 =
      aa j+3^(d+j)*W+3^(2*d)*(M+aa j*W^2) := by
  simp only [lowPart,middlePart,pow_mul',pow_add,←two j]
  ring

/-- Terms involving three high marks lie outside the requested third block. -/
lemma cube_expr (j d : ℕ) (W M : ℤ) :
    upperRow j (lowPart d W) (middlePart d W M) (highPart d M) =
      (B j:ℤ) + 3^(d+j+1)*(aa j*W) + 3^(2*d+j+1)*(M+aa j*W^2) +
        3^(3*d)*(6*aa j*W*M+(B j:ℤ)*W^3) := by
  simp only [upperRow,lowPart,middlePart,highPart,pow_add,pow_mul',pow_one]
  linear_combination (3*(3:ℤ)^d*W+3*((3:ℤ)^d)^2*W^2)*B_form j +
    (3*((3:ℤ)^d)^2*M)*two j

lemma sparse_square (hs : Separated J b S) (hj : j ≤ J)
    (hd : 2*b+J+1 ≤ d) (ha : 2*d+2*b+J+1 ≤ a) :
    Word (a-1) (middlePart d (marks S 3) (off S 3) + aa j*(lowPart d (marks S 3))^2) := by
  rw [square_expr]
  have h := ((word3 j).pad (by omega : j ≤ d+j)).join (one_sum hs)
  exact ((h.pad (by omega : d+j+(b+1) ≤ 2*d)).join (double_sum hs hj)).pad (by omega)

lemma sparse_cube (hs : Separated J b S) (hj : j ≤ J)
    (hd : 2*b+J+1 ≤ d) (ha : a ≤ 3*d) :
    CleanTo a (upperRow j (lowPart d (marks S 3)) (middlePart d (marks S 3) (off S 3))
      (highPart d (off S 3))) := by
  have hw := ((word_B j).pad (by omega : 2*j ≤ d+j+1)).join (repeat_sum hs hj)
  have h := (hw.pad (by omega : d+j+1+(b+J) ≤ 2*d+j+1)).join (double_sum hs hj)
  rw [cube_expr]
  exact clean_congr (of_word h a) (Int.ModEq.of_dvd (pow_dvd_pow _ ha)
    (Int.ModEq.symm (Int.add_mul_emod_self_left ..)))

/-- The entire set of high positions may be prescribed subject to pair separation.
At every layer in the stated interval the full third block is clean. -/
theorem sparse_lift (hs : Separated J b S) (hd : 2*b+J+1 ≤ d)
    (ha : 2*d+2*b+J+1 ≤ a) (hc : a ≤ 3*d) (limit : ℕ) :
    ∃ e > limit, HalfChain a J a e ∧ lowBlock a e=1+3^d*marks S 3 := by
  let x := lowPart d (marks S 3)
  let Z := middlePart d (marks S 3) (off S 3)
  let z := highPart d (off S 3)
  let R := fun j => upperRow j x Z z
  have small : Word (d+(b+1)) x := (Word.one (by omega : 0 < d)).join (one_sum hs)
  have hx : Word a x := small.pad (by omega)
  have hu : x%3 = 1 := by
    have h : (3:ℤ) ∣ 3^d := pow_dvd_pow _ (by omega : 1 ≤ d)
    rw [show x=1+3^d*marks S 3 by rfl,Int.add_emod,
      Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)]
    decide
  have hm : Word (2*b+J) (off S 3) := by
    simpa only [show aa 0=0 by rfl,zero_mul,add_zero] using double_sum hs (Nat.zero_le J)
  have hz : Word a z := (hm.shift (2*d+1)).pad (by omega)
  have vis (j : ℕ) (_ : j ≤ J) : Visible 0 a (upperRow j x Z z) (R j) := by
    refine ⟨clean_at (by intro i hi; omega),?_⟩
    rw [pow_zero,Int.ediv_one]
  obtain ⟨e,hl,hp,_,h⟩ := lift (J:=J) (w:=0) (p:=0) (n:=a) (by omega : 1 ≤ a)
    (by omega) hx hu hz.nonneg (fun _ => hz)
    (fun j hj => sparse_square hs hj hd ha) vis limit 0
  have hxe : lowBlock a e = x := hp.2.2
  refine ⟨e,hl,⟨hp.2.1,?_,?_⟩,hxe⟩
  · intro j hj
    simpa only [Nat.add_zero] using (h j hj).clean (sparse_cube hs hj hd hc)
  · rw [hxe]
    exact small.lt.trans_le (pow_le_pow_right₀ (by decide) (by omega))

end Sparse
end Erdos406Runs.Intervals.Long.Gap
