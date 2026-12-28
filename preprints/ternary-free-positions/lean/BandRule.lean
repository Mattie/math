module

public import Defect

@[expose] public section

/-! Exact criterion for independent positions in the band where cubic
terms involving three marked digits vanish at the observation boundary. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Erdos406Runs.FirstZeroLow GapExample Finset

namespace Sparse

variable {J j a b d : ℕ} {S P : Finset ℕ}

structure Rule (J : ℕ) (P : Finset ℕ) : Prop where
  distance : ∀ p ∈ P, ∀ q ∈ P, p < q → p+J < q
  distinct : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P,
    p < q → r < s → p+q=r+s → p=r ∧ q=s
  defect : ∀ p ∈ P, ∀ i ∈ P, ∀ q ∈ P, p < i → i < q → 2*i ≤ p+q ∨ p+q+J < 2*i

theorem free_rule (hf : Free a J P) (hj : 6 ≤ J) (ha : 6 ≤ a) : Rule J P :=
  ⟨fun _ hp _ hq => hf.distance hj ha hp hq,
   fun _ hp _ hq _ hr _ hs => hf.weak_sidon hj ha hp hq hr hs,
   fun _ hp _ hi _ hq => hf.defect hj ha hp hi hq⟩

structure Band (J b : ℕ) (S : Finset ℕ) : Prop where
  small : ∀ i ∈ S, i ≤ b
  rule : Rule J S

lemma Band.single (hs : Band J b S) : Spaced S id (J+1) := by
  intro u hu v hv hn
  rcases lt_or_gt_of_ne hn with lt|gt
  · exact Or.inl (hs.rule.distance u hu v hv lt)
  · exact Or.inr (hs.rule.distance v hv u hu gt)

lemma disjointSum {α : Type} {s : Finset α} {k w : α → ℕ} {n : ℕ} {f : α → ℤ}
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → k x+w x ≤ k y ∨ k y+w y ≤ k x)
    (room : ∀ x ∈ s, k x+w x ≤ n) (hf : ∀ x ∈ s, Word (w x) (f x)) :
    Word n (∑ x ∈ s, f x * 3^k x) := by
  classical
  induction s using Finset.strongInductionOn generalizing n with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx,hmax⟩ := s.exists_max_image k hs
      rw [←sum_erase_add _ _ hx]
      have ih' := fun m r => ih (s.erase x) (erase_ssubset hx) (n:=m)
        (fun u hu v hv => sep u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
        r (fun u hu => hf u (mem_of_mem_erase hu))
      by_cases hz : w x=0
      · have h := hf x hx
        have h₀ := h.nonneg
        have h₁ := h.lt
        rw [hz,pow_zero] at h₁
        rw [show f x=0 by omega,zero_mul,add_zero]
        exact ih' n (fun z h => room z (mem_of_mem_erase h))
      have small (y : α) (hy : y ∈ s.erase x) : k y+w y ≤ k x := by
        obtain ⟨ne,hy⟩ := mem_erase.mp hy
        have := hmax y hy
        have := sep y hy x hx ne
        omega
      rw [mul_comm (f x)]
      exact ((ih' _ small).join (hf x hx)).pad (room x hx)
    · simp only [not_nonempty_iff_eq_empty.mp hs,sum_empty]
      exact Word.zero _

def slot (j : ℕ) (p : Pair) := if p.1=p.2 then pairIndex p else pairIndex p+j
def size (j : ℕ) (p : Pair) := if p.1=p.2 then j else 1
def digit (j : ℕ) (p : Pair) := if p.1=p.2 then aa j else (1:ℤ)

lemma Band.cross (hs : Band J b S) (hj : j ≤ J)
    {p i q : ℕ} (hp : p ∈ S) (hi : i ∈ S) (hq : q ∈ S) (h : p < q) :
    i+i+j ≤ p+q+j ∨ p+q+j+1 ≤ i+i := by
  by_cases hl : p < i
  · by_cases hr : i < q
    · have := hs.rule.defect p hp i hi q hq hl hr
      omega
    have := hs.rule.distance p hp q hq h
    omega
  omega

lemma Band.nonoverlap (hs : Band J b S) (hj : j ≤ J) (u : Pair) (hu : u ∈ pairs S)
    (v : Pair) (hv : v ∈ pairs S) (hn : u ≠ v) :
    slot j u+size j u ≤ slot j v ∨ slot j v+size j v ≤ slot j u := by
  obtain ⟨p,q⟩ := u
  obtain ⟨r,s⟩ := v
  obtain ⟨hp,hq,h₁⟩ := inPair hu
  obtain ⟨hr,ht,h₂⟩ := inPair hv
  simp only [slot,size,pairIndex,ne_eq,Prod.mk.injEq] at *
  by_cases he : p=q
  · subst q
    by_cases h : r=s
    · subst s
      simp only [ite_true]
      rcases lt_trichotomy p r with lt|lt|lt
      · have := hs.rule.distance p hp r hr lt
        omega
      · omega
      · have := hs.rule.distance r hr p hp lt
        omega
    simp only [ite_true,ite_eq_right h]
    exact hs.cross hj hr hp ht (by omega)
  by_cases h : r=s
  · subst s
    simp only [ite_true,ite_eq_right he]
    exact (hs.cross hj hp hr hq (by omega)).symm
  have hne : p+q ≠ r+s := fun eq => hn
    (hs.rule.distinct p hp q hq r hr s ht (by omega) (by omega) eq)
  simp only [ite_eq_right he,ite_eq_right h]
  omega

lemma band_one (hs : Band J b S) : Word (b+1) (marks S 3) := by
  simpa only [marks,id_eq,one_mul] using
    wordSum (n:=b+1) (f:=fun _ => 1) (hs.single.less (by omega : 1 ≤ J+1))
      (fun i hi => Nat.succ_le_succ (hs.small i hi)) (fun _ _ => Word.one (by decide))

lemma band_repeat (hs : Band J b S) (hj : j ≤ J) :
    Word (b+J) (aa j*marks S 3) := by
  simpa only [marks,id_eq,mul_sum] using
    wordSum (n:=b+J) (f:=fun _ => aa j) (hs.single.less (by omega : J ≤ J+1))
      (fun i hi => Nat.add_le_add_right (hs.small i hi) J) (fun _ _ => (word3 j).pad hj)

lemma band_double (hs : Band J b S) (hj : j ≤ J) :
    Word (2*b+J) (off S 3 + aa j*(marks S 3)^2) := by
  have h := disjointSum (f:=digit j) (n:=2*b+J) (hs.nonoverlap hj) (by
    intro p hp
    obtain ⟨h₁,h₂,hle⟩ := inPair hp
    have := hs.small _ h₁
    have := hs.small _ h₂
    unfold slot size pairIndex
    split <;> omega) (by
    intro p _
    unfold digit size
    split
    · exact word3 j
    · exact Word.one (by decide))
  have eq (p : Pair) : digit j p * 3^slot j p = Layout.sqCoeff j p * 3^pairIndex p := by
    by_cases he : p.1=p.2
    · simp [digit,slot,Layout.sqCoeff,pairMult,he]
    · simp only [digit,slot,Layout.sqCoeff,pairMult,ite_eq_right he,pow_add,← two j]
      ring
  simp only [eq,Layout.sqCoeff,add_mul,sum_add_distrib,mul_assoc,←mul_sum] at h
  rw [marksSq,off]
  exact h

lemma band_square (hs : Band J b S) (hj : j ≤ J)
    (hd : 2*b+J+1 ≤ d) (ha : 2*d+2*b+J+1 ≤ a) :
    Word (a-1) (middlePart d (marks S 3) (off S 3) + aa j*(lowPart d (marks S 3))^2) := by
  rw [square_expr]
  have h := ((word3 j).pad (by omega : j ≤ d+j)).join (band_one hs)
  exact ((h.pad (by omega : d+j+(b+1) ≤ 2*d)).join (band_double hs hj)).pad (by omega)

lemma band_cube (hs : Band J b S) (hj : j ≤ J)
    (hd : 2*b+J+1 ≤ d) (ha : a ≤ 3*d) :
    CleanTo a (upperRow j (lowPart d (marks S 3)) (middlePart d (marks S 3) (off S 3))
      (highPart d (off S 3))) := by
  have hw := ((word_B j).pad (by omega : 2*j ≤ d+j+1)).join (band_repeat hs hj)
  have h := (hw.pad (by omega : d+j+1+(b+J) ≤ 2*d+j+1)).join (band_double hs hj)
  rw [cube_expr]
  exact clean_congr (of_word h a) (Int.ModEq.of_dvd (pow_dvd_pow _ ha)
    (Int.ModEq.symm (Int.add_mul_emod_self_left ..)))

theorem band_lift (hs : Band J b S) (hd : 2*b+J+1 ≤ d)
    (ha : 2*d+2*b+J+1 ≤ a) (hc : a ≤ 3*d) (limit : ℕ) :
    ∃ e > limit, HalfChain a J a e ∧ lowBlock a e=1+3^d*marks S 3 := by
  let x := lowPart d (marks S 3)
  let Z := middlePart d (marks S 3) (off S 3)
  let z := highPart d (off S 3)
  let R := fun j => upperRow j x Z z
  have small : Word (d+(b+1)) x := (Word.one (by omega : 0 < d)).join (band_one hs)
  have hx : Word a x := small.pad (by omega)
  have hu : x%3 = 1 := by
    have h : (3:ℤ) ∣ 3^d := pow_dvd_pow _ (by omega : 1 ≤ d)
    rw [show x=1+3^d*marks S 3 by rfl,Int.add_emod,
      Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)]
    decide
  have hm : Word (2*b+J) (off S 3) := by
    simpa only [show aa 0=0 by rfl,zero_mul,add_zero] using band_double hs (Nat.zero_le J)
  have hz : Word a z := (hm.shift (2*d+1)).pad (by omega)
  have vis (j : ℕ) (_ : j ≤ J) : Visible 0 a (upperRow j x Z z) (R j) := by
    refine ⟨clean_at (by intro i hi; omega),?_⟩
    rw [pow_zero,Int.ediv_one]
  obtain ⟨e,hl,hp,_,h⟩ := lift (J:=J) (w:=0) (p:=0) (n:=a) (by omega : 1 ≤ a)
    (by omega) hx hu hz.nonneg (fun _ => hz)
    (fun j hj => band_square hs hj hd ha) vis limit 0
  have hxe : lowBlock a e = x := hp.2.2
  refine ⟨e,hl,⟨hp.2.1,?_,?_⟩,hxe⟩
  · intro j hj
    simpa only [Nat.add_zero] using (h j hj).clean (band_cube hs hj hd hc)
  · rw [hxe]
    exact small.lt.trans_le (pow_le_pow_right₀ (by decide) (by omega))

lemma band_realize (hr : Rule J P) (hp : ∀ i ∈ P, d ≤ i ∧ i ≤ d+b)
    (ha : 2*d+2*b+J+1 ≤ a) (hc : a ≤ 3*d)
    {T : Finset ℕ} (ht : T ⊆ P) (limit : ℕ) :
    ∃ e > limit, HalfChain a J a e ∧ onesAt a e=insert 0 T := by
  let U := T.image (fun i => i-d)
  have back (u : ℕ) (hu : u ∈ U) : d+u ∈ T ∧ u ≤ b := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    have h := hp _ (ht hv)
    rw [Nat.add_sub_of_le h.1]
    exact ⟨hv,by omega⟩
  have mem (u : ℕ) (hu : u ∈ U) : d+u ∈ P := ht (back u hu).1
  have hs : Band J b U := by
    refine ⟨fun u hu => (back u hu).2,⟨?_,?_,?_⟩⟩
    · intro p h₁ q h₂ lt
      have := hr.distance _ (mem p h₁) _ (mem q h₂) (by omega)
      omega
    · intro p h₁ q h₂ r h₃ s h₄ lt lt' he
      have := hr.distinct _ (mem p h₁) _ (mem q h₂) _ (mem r h₃) _ (mem s h₄)
        (by omega) (by omega) (by omega)
      omega
    · intro p h₁ i h₂ q h₃ lt lt'
      have := hr.defect _ (mem p h₁) _ (mem i h₂) _ (mem q h₃) (by omega) (by omega)
      omega
  have eq : U.image (fun i => d+i) = T := by
    ext u
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact (back v hv).1
    · intro h
      exact mem_image.mpr ⟨u-d,mem_image.mpr ⟨u,h,rfl⟩,Nat.add_sub_of_le (hp _ (ht h)).1⟩
  obtain ⟨e,hl,ch,hx⟩ := band_lift hs (by omega) ha hc limit
  refine ⟨e,hl,ch,?_⟩
  rw [realized_positions hx (by omega) hs.small (by omega),positions,eq]

/-- In this band the three local tests are necessary and sufficient. -/
theorem band_iff (hj : 6 ≤ J) (hp : ∀ i ∈ P, d ≤ i ∧ i ≤ d+b)
    (ha : 2*d+2*b+J+1 ≤ a) (hc : a ≤ 3*d) : Free a J P ↔ Rule J P := by
  refine ⟨fun hf => free_rule hf hj (by omega),fun hr => ⟨?_,?_⟩⟩
  · intro h
    have := hp 0 h
    omega
  intro T ht
  obtain ⟨e,_,h,h'⟩ := band_realize hr hp ha hc ht 0
  exact ⟨e,h,h'⟩

end Sparse
end Erdos406Runs.Intervals.Long.Gap
