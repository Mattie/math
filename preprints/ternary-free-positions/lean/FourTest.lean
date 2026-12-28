module

public import BandRule

@[expose] public section

/-! A sharp four-position test for exact supports above the lower third. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Finset

namespace Sparse

variable {J a d m : ℕ} {P : Finset ℕ}

/-- One occurrence suffices in the local tests. -/
def LocalTest (a J m : ℕ) (P : Finset ℕ) :=
  ∀ T ⊆ P, T.card ≤ m → ∃ e, HalfChain a J a e ∧ onesAt a e=insert 0 T

lemma local_free (h : LocalTest a J m P) (hz : 0 ∉ P) {T : Finset ℕ}
    (ht : T ⊆ P) (hc : T.card ≤ m) : Free a J T :=
  ⟨fun h => hz (ht h),fun _ hu => h _ (Subset.trans hu ht) ((card_le_card hu).trans hc)⟩

lemma local_rule (hj : 6 ≤ J) (ha : 6 ≤ a) (h : LocalTest a J 4 P) (hz : 0 ∉ P) :
    Rule J P ∧ ∀ p ∈ P, 2*p+J+1 ≤ a := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p hp q hq lt
    have hf := local_free h hz (T:={p,q}) (by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨hp,hq⟩) (by
      have := card_insert_le p ({q} : Finset ℕ)
      rw [card_singleton] at this
      omega)
    exact hf.distance hj ha (by simp) (by simp) lt
  · intro p hp q hq r hr s hs lt lt' he
    have hf := local_free h hz (T:={p,q,r,s}) (by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hp,hq,hr,hs⟩) (by
      have := card_insert_le p ({q,r,s} : Finset ℕ)
      have := card_insert_le q ({r,s} : Finset ℕ)
      have hh := card_insert_le r ({s} : Finset ℕ)
      rw [card_singleton] at hh
      omega)
    exact hf.weak_sidon hj ha (by simp) (by simp) (by simp) (by simp) lt lt' he
  · intro p hp i hi q hq lt lt'
    have hf := local_free h hz (T:={p,i,q}) (by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hp,hi,hq⟩) (by
      have := card_insert_le p ({i,q} : Finset ℕ)
      have hh := card_insert_le i ({q} : Finset ℕ)
      rw [card_singleton] at hh
      omega)
    exact hf.defect hj ha (by simp) (by simp) (by simp) lt lt'
  · intro p hp
    have hf := local_free h hz (T:={p}) (singleton_subset_iff.mpr hp) (by simp)
    exact (hf.limits hj ha (mem_singleton_self _)).2

/-- The exact support criterion on the whole high range. -/
theorem high_realize (hP : P.Nonempty) (low : ∀ p ∈ P, a ≤ 3*p)
    (hr : Rule J P) (high : ∀ p ∈ P, 2*p+J+1 ≤ a)
    {T : Finset ℕ} (ht : T ⊆ P) (limit : ℕ) :
    ∃ e > limit, HalfChain a J a e ∧ onesAt a e=insert 0 T := by
  obtain ⟨v,hv,hm⟩ := P.exists_max_image id hP
  have hv₀ := low v hv
  have hv₁ := high v hv
  let d := (a+2)/3
  apply band_realize (d:=d) (b:=v-d) hr _ _ _ ht limit
  · intro p hp
    have := low p hp
    have h : p ≤ v := hm _ hp
    dsimp [d]
    omega
  · dsimp [d]
    omega
  · dsimp [d]
    omega

theorem high_iff (hP : P.Nonempty) (hj : 6 ≤ J) (ha : 6 ≤ a)
    (low : ∀ p ∈ P, a ≤ 3*p) :
    Free a J P ↔ Rule J P ∧ ∀ p ∈ P, 2*p+J+1 ≤ a := by
  refine ⟨fun h => ⟨free_rule h hj ha,fun _ hp => (h.limits hj ha hp).2⟩,?_⟩
  rintro ⟨hr,high⟩
  refine ⟨fun h => ?_,?_⟩
  · have := low 0 h
    omega
  intro T ht
  obtain ⟨e,_,he,h⟩ := high_realize hP low hr high ht 0
  exact ⟨e,he,h⟩

theorem four_test (hj : 6 ≤ J) (ha : 6 ≤ a) (low : ∀ p ∈ P, a ≤ 3*p) :
    Free a J P ↔ LocalTest a J 4 P := by
  refine ⟨fun h _ ht _ => h.2 _ ht,fun h => ?_⟩
  have hz : 0 ∉ P := by
    intro h
    have := low 0 h
    omega
  by_cases hs : P.Nonempty
  · exact (high_iff hs hj ha low).mpr (local_rule hj ha h hz)
  · exact local_free h hz (Subset.refl P) (by simp [not_nonempty_iff_eq_empty.mp hs])

lemma ordered_four {T : Finset ℕ} (hc : T.card ≤ 3) {p q r s : ℕ}
    (hp : p ∈ T) (hq : q ∈ T) (hr : r ∈ T) (hs : s ∈ T)
    (h₁ : p < q) (h₂ : q < r) (h₃ : r < s) : False := by
  have ht : ({p,q,r,s} : Finset ℕ) ⊆ T := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hp,hq,hr,hs⟩
  have h := card_le_card ht
  rw [card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),
    card_insert_of_notMem (by simp; omega),card_singleton] at h
  omega

lemma three_multiples {T : Finset ℕ} (hc : T.card ≤ 3) (hm : ∀ i ∈ T, J+1 ∣ i) :
    Rule J T := by
  constructor
  · intro p hp q hq lt
    have h := gap_mul (hm _ hp) (hm _ hq) lt.ne
    unfold Erdos406Runs.Intervals.Gap at h
    omega
  · intro p hp q hq r hr s hs lt lt' he
    rcases lt_trichotomy p r with hl|hl|hl
    · exact (ordered_four hc hp hr hs hq hl lt' (by omega)).elim
    · omega
    · exact (ordered_four hc hr hp hq hs hl lt (by omega)).elim
  · intro p hp i hi q hq _ _
    by_cases he : 2*i=p+q
    · exact Or.inl he.le
    have h := gap_mul (dvd_mul_of_dvd_right (hm _ hi) 2) (dvd_add (hm _ hp) (hm _ hq)) he
    unfold Erdos406Runs.Intervals.Gap at h
    omega

def progression (J : ℕ) : Finset ℕ := {7*(J+1),8*(J+1),9*(J+1),10*(J+1)}

/-- Every three-position test passes, but the four positions have a repeated sum. -/
theorem four_sharp (hj : 6 ≤ J) :
    (progression J).card=4 ∧ (∀ p ∈ progression J, 21*(J+1) ≤ 3*p) ∧
    LocalTest (21*(J+1)) J 3 (progression J) ∧ ¬ Free (21*(J+1)) J (progression J) := by
  let m := J+1
  have bounds (p : ℕ) (hp : p ∈ progression J) :
      7*m ≤ p ∧ p ≤ 10*m ∧ J+1 ∣ p := by
    simp only [progression,mem_insert,mem_singleton] at hp
    dsimp [m]
    rcases hp with rfl|rfl|rfl|rfl <;> exact ⟨by omega,by omega,dvd_mul_left ..⟩
  refine ⟨?_,?_,?_,?_⟩
  · unfold progression
    rw [card_insert_of_notMem (by simp),card_insert_of_notMem (by simp),
      card_insert_of_notMem (by simp),card_singleton]
  · intro p hp
    have := bounds p hp
    dsimp [m] at this
    omega
  · intro T ht hc
    have hr := three_multiples hc (J:=J) (fun i hi => (bounds i (ht hi)).2.2)
    obtain ⟨e,_,he,hp⟩ := band_realize (d:=7*m) (b:=3*m) (a:=21*(J+1)) hr (by
      intro p hp
      have := bounds p (ht hp)
      omega) (by dsimp [m]; omega) (by dsimp [m]; omega) (Subset.refl T) 0
    exact ⟨e,he,hp⟩
  · intro hf
    exact hf.four hj (by omega) (p:=7*(J+1)) (q:=8*(J+1)) (r:=9*(J+1)) (s:=10*(J+1))
      (by simp [progression]) (by simp [progression]) (by simp [progression])
      (by simp [progression]) (by omega) (by omega) (by omega) (by omega)

end Sparse
end Erdos406Runs.Intervals.Long.Gap
