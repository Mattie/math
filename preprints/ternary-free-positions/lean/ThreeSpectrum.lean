module

public import ThreeMinimum

@[expose] public section

/-! A complete threshold for three ones in a seven-row half chain. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap.Three
open Erdos406Runs.Witness Erdos406Runs.Restart Finset Sparse

variable {a d r : ℕ}

private lemma between {x y z : ℤ} {lo hi : ℕ}
    (ha : lo ≤ a) (hb : a ≤ hi) (hl : 1 ≤ lo) (hx : Word ((lo+1)/2) x)
    (hu : x%3=1) (hz : Word hi z) (sq : ∀ j ≤ 6, Word (lo-1) (y+aa j*x^2))
    (cb : ∀ j ≤ 6, CleanTo hi (upperRow j x y z)) (limit : ℕ) :
    ∃ e > limit, HalfChain a 6 a e ∧ lowBlock a e=x := by
  let t := z%3^a
  have ht : Word a t := hz.residue hb
  have vis (j : ℕ) (_ : j ≤ 6) : Visible 0 a (upperRow j x y t) (upperRow j x y t) := by
    refine ⟨clean_at (by intro i hi; omega),?_⟩
    rw [pow_zero,Int.ediv_one]
  obtain ⟨e,he,hp,_,rows⟩ := lift (J:=6) (w:=0) (p:=0) (n:=a) (by omega : 1 ≤ a)
    (by omega) (hx.pad (by omega)) hu ht.nonneg (fun _ => ht)
    (fun j hj => (sq j hj).pad (by omega)) vis limit 0
  have heq : lowBlock a e=x := hp.2.2
  refine ⟨e,he,⟨hp.2.1,?_,?_⟩,heq⟩
  · intro j hj
    have eq : z ≡ t [ZMOD (3:ℤ)^a] := (Int.emod_emod ..).symm
    exact (rows j hj).clean (clean_congr (shorten (cb j hj) hb)
      ((eq.add_right _).add_right _))
  · rw [heq]
    exact hx.lt.trans_le (pow_le_pow_right₀ (by decide) (by omega))

def X' : ℤ := 1+3^17+3^25
def Y' : ℤ := 239408755632959644642743
def z' : ℤ := 18842668920646248513056993874

set_option maxRecDepth 16384 in
private lemma little (ha : 55 ≤ a) (hb : a ≤ 56) (limit : ℕ) :
    ∃ e > limit, HalfChain a 6 a e ∧ lowBlock a e=X := by
  refine between (y:=Y) (z:=z₀) ha hb (by decide) (smallWord _ _ (by decide +kernel))
    (by decide) (smallWord _ _ (by decide +kernel)) square ?_ limit
  intro j hj
  unfold CleanTo
  apply smallWord
  interval_cases j <;> decide +kernel

set_option maxRecDepth 16384 in
private lemma medium (ha : 57 ≤ a) (hb : a ≤ 67) (limit : ℕ) :
    ∃ e > limit, HalfChain a 6 a e ∧ lowBlock a e=X' := by
  refine between (y:=Y') (z:=z') ha hb (by decide) (smallWord _ _ (by decide +kernel))
    (by decide) (smallWord _ _ (by decide +kernel)) ?_ ?_ limit
  · intro j hj
    apply smallWord
    interval_cases j <;> decide +kernel
  · intro j hj
    unfold CleanTo
    apply smallWord
    interval_cases j <;> decide +kernel

private lemma pairRule (hr : 6 < r) : Rule 6 {d,d+r} := by
  constructor
  · intro p hp q hq lt
    simp only [mem_insert,mem_singleton] at hp hq
    omega
  · intro p hp q hq s hs t ht h h' _
    simp only [mem_insert,mem_singleton] at hp hq hs ht
    omega
  · intro p hp i hi q hq h h'
    simp only [mem_insert,mem_singleton] at hp hi hq
    omega

private lemma fixed_marks (ha : 55 ≤ a) (limit : ℕ) :
    let p := if a ≤ 56 then 16 else if a ≤ 67 then 17 else (a+2)/3
    let r := if a ≤ 67 then 8 else 7
    ∃ e > limit, HalfChain a 6 a e ∧ onesAt a e={0,p,p+r} := by
  dsimp only
  by_cases h : a ≤ 56
  · rw [ite_eq_left h,ite_eq_left (by omega : a ≤ 67)]
    obtain ⟨e,he,ch,hx⟩ := little ha h limit
    have heq : lowBlock a e=1+3^16*marks {0,8} 3 := by
      rw [hx,marks,sum_insert (by decide),sum_singleton]
      decide
    exact ⟨e,he,ch,
      (realized_positions (b:=8) heq (by decide)
        (by intro i hi; simp at hi; omega) (by omega)).trans (by decide)⟩
  by_cases h' : a ≤ 67
  · rw [ite_eq_right h, ite_eq_left h', ite_eq_left h']
    obtain ⟨e,he,ch,hx⟩ := medium (by omega) h' limit
    have heq : lowBlock a e=1+3^17*marks {0,8} 3 := by
      rw [hx,marks,sum_insert (by decide),sum_singleton]
      decide
    exact ⟨e,he,ch,
      (realized_positions (b:=8) heq (by decide)
        (by intro i hi; simp at hi; omega) (by omega)).trans (by decide)⟩
  let m := (a+2)/3
  rw [ite_eq_right h, ite_eq_right h', ite_eq_right h']
  refine high_realize (P:={m,m+7}) (by simp) ?_ (pairRule (by decide : 6 < 7))
    ?_ (Subset.refl _) limit
  all_goals intro p hp; simp at hp; dsimp [m] at *; omega

theorem weight_three_spectrum (ha : 6 ≤ a) (limit : ℕ) :
    (∃ e > limit, HalfChain a 6 a e ∧ (onesAt a e).card=3) ↔ 55 ≤ a := by
  refine ⟨fun h => (weight_three_minimum limit).2 ⟨ha,h⟩,fun h => ?_⟩
  let d := if a ≤ 56 then 16 else if a ≤ 67 then 17 else (a+2)/3
  let r := if a ≤ 67 then 8 else 7
  have hd : 6 < d := by dsimp [d]; split_ifs <;> omega
  have hr : 6 < r := by dsimp [r]; split_ifs <;> omega
  obtain ⟨e,he,ch,hx⟩ := fixed_marks h limit
  change onesAt a e={0,d,d+r} at hx
  refine ⟨e,he,ch,?_⟩
  rw [hx,card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),
    card_singleton]

private lemma one_position {p : ℕ} (hd : 6 < p) (hb : 2*p+7 ≤ a) (limit : ℕ) :
    ∃ e > limit, HalfChain a 6 a e ∧ onesAt a e=insert 0 {p} := by
  obtain ⟨e,he,ch,hx⟩ := realize_gap hd (by omega) hb limit
  have small := (chain_iff_square (by omega) (by decide : 2 ≤ 6)
    (by omega) le_rfl ch.1 ch.2.1).mp ch
  have h : lowBlock a e=1+3^p*marks {0} 3 := by simp [hx,marks]
  refine ⟨e,he,half_chain_iff.mpr ⟨ch.1,ch.2.1,small.trans_le
    (pow_le_pow_right₀ (by decide) (by omega))⟩,?_⟩
  rw [realized_positions (b:=0) h (by omega) (by simp) (by omega)]
  simp [positions]

theorem two_independent (ha : 55 ≤ a) :
    ∃ P : Finset ℕ, P.card=2 ∧ 0 ∉ P ∧
      ∀ T ⊆ P, ∀ limit : ℕ, ∃ e > limit, HalfChain a 6 a e ∧ onesAt a e=insert 0 T := by
  -- Use one fixed pair for every requested cutoff.
  let p := if a ≤ 56 then 16 else if a ≤ 67 then 17 else (a+2)/3
  let r := if a ≤ 67 then 8 else 7
  have bounds : 6 < p ∧ 6 < r ∧ 2*(p+r)+7 ≤ a := by
    dsimp [p,r]; split_ifs <;> omega
  refine ⟨{p,p+r},by rw [card_insert_of_notMem (by simp; omega),card_singleton],
    by simp; omega,?_⟩
  intro T ht limit
  have full : ∃ e > limit, HalfChain a 6 a e ∧ onesAt a e={0,p,p+r} := by
    exact fixed_marks ha limit
  have sub : T=∅ ∨ T={p} ∨ T={p+r} ∨ T={p,p+r} := by
    have h (i : ℕ) (hi : i ∈ T) : i=p ∨ i=p+r := by simpa using ht hi
    by_cases h₁ : p ∈ T <;> by_cases h₂ : p+r ∈ T
    · exact Or.inr (Or.inr (Or.inr (by ext i; simp; specialize h i; grind)))
    · exact Or.inr (Or.inl (by ext i; simp; specialize h i; grind))
    · exact Or.inr (Or.inr (Or.inl (by ext i; simp; specialize h i; grind)))
    · exact Or.inl (by ext i; simp; specialize h i; grind)
  rcases sub with rfl|rfl|rfl|rfl
  · exact band_realize (d:=(a+2)/3) (b:=0) (P:=∅)
      (by constructor <;> simp) (by simp) (by omega) (by omega) (Subset.refl _) limit
  · exact one_position bounds.1 (by omega) limit
  · exact one_position (by omega) bounds.2.2 limit
  · exact full

private lemma unit_weight {e : ℕ} (ha : 1 ≤ a) (hx : lowBlock a e=1) :
    (onesAt a e).card=1 := by
  have u : onesAt a e = {0} := by
    ext i
    simp only [onesAt,mem_filter,mem_range,hx,mem_singleton]
    by_cases hi : i=0
    · subst i; simp [bit]; omega
    have lt : (1:ℤ) < 3^i := one_lt_pow₀ (by decide) hi
    simp [bit,Int.ediv_eq_zero_of_lt (by decide) lt,hi]
  rw [u,card_singleton]

theorem exact_three (ha : 1 ≤ a) (limit : ℕ) :
    (∃ e > limit, HalfChain a 6 a e ∧ (onesAt a e).card=3) ↔ a=5 ∨ 55 ≤ a := by
  by_cases h : 6 ≤ a
  · rw [weight_three_spectrum h]
    omega
  constructor
  · rintro ⟨e,he,ch,hw⟩
    have ne : lowBlock a e ≠ 1 := fun hx => by have := unit_weight ha hx; omega
    have := (half_threshold ha (by decide : 6 ≤ 6) (min_le_left ..) le_rfl limit).mp
      ⟨e,he,ch,ne⟩
    omega
  · rintro (rfl|bad)
    · obtain ⟨he,hx,cl⟩ := exception_chain limit
      refine ⟨exceptionExponent limit,by unfold exceptionExponent; omega,
        ⟨he,fun j _ => cl j,by rw [hx]; decide⟩,?_⟩
      rw [onesAt,hx]
      decide
    · omega

theorem two_free_spectrum (ha : 1 ≤ a) :
    (∃ P : Finset ℕ, P.card=2 ∧ Free a 6 P) ↔ 55 ≤ a := by
  constructor
  · rintro ⟨P,hc,hz,ok⟩
    obtain ⟨e,ch,hx⟩ := ok P (Subset.refl _)
    have he : 0 < e := Nat.pos_of_ne_zero (fun h => ch.1.2 (by rw [h]; simp))
    have h := (exact_three ha 0).mp ⟨e,he,ch,by rw [hx,card_insert_of_notMem hz,hc]⟩
    rcases h with rfl|h
    · obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < P.card)
      obtain ⟨f,hf,hs⟩ := ok {p} (singleton_subset_iff.mpr hp)
      have h₂ : (onesAt 5 f).card=2 := by
        rw [hs,card_insert_of_notMem (fun h => hz (singleton_subset_iff.mpr hp h)),card_singleton]
      have ne : lowBlock 5 f ≠ 1 := fun h => by have := unit_weight (by decide) h; omega
      have h₃ := (small_layers (by decide : 2 ≤ 5) (by decide) hf.1 hf.2.1
        (half_chain_iff.mp hf).2.2 ne).2
      rw [onesAt,h₃] at h₂
      exact (by decide : ((range 5).filter (fun i => bit 13 i = 1)).card ≠ 2) h₂ |>.elim
    · exact h
  · intro h
    obtain ⟨P,hc,hz,ok⟩ := two_independent h
    refine ⟨P,hc,hz,fun T ht => ?_⟩
    obtain ⟨e,_,ch,hx⟩ := ok T ht 0
    exact ⟨e,ch,hx⟩

#print axioms weight_three_spectrum
#print axioms exact_three
#print axioms two_independent
#print axioms two_free_spectrum
end Erdos406Runs.Intervals.Long.Gap.Three
