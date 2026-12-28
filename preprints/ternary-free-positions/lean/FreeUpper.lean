module

public import SidonPositions

@[expose] public section

/-! A four-mark obstruction and an upper bound on sets of free positions.
The hypothesis is exact support for every subset, with a possibly different
actual chain for each. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Paired Paired.Balanced Finset

namespace Sparse

variable {p q r s J a e h : ℕ} {S : Finset ℕ} {x L : ℤ}

/-- Two representations of a sum give a factor 4 isolated at that column. -/
lemma collision_split (hp : 5 ≤ p) (hpq : p+5 ≤ q) (hqr : q+5 ≤ r)
    (hrs : r+5 ≤ s) (hs : p+s=h) (hr : q+r=h)
    (hx : x=1+3^p+3^q+3^r+3^s) :
    ∃ L : ℤ, 0 ≤ L ∧ 8*L < (3:ℤ)^h ∧
      x^2 ≡ L+4*3^h [ZMOD (3:ℤ)^(h+2)] := by
  let l : ℤ := 1+2*(3^p+3^q+3^r+3^s)+3^(p+p)+2*3^(p+q)+2*3^(p+r)+3^(q+q)
  have b (i : ℕ) (hi : i+5 ≤ h) : 243*(3:ℤ)^i ≤ 3^h := by
    rw [mul_comm,show (243:ℤ) = 3^5 by decide,←pow_add]
    exact pow_le_pow_right₀ (by decide) hi
  refine ⟨l,by dsimp [l]; positivity,?_,?_⟩
  · have b0 := b 0 (by omega)
    rw [pow_zero] at b0
    dsimp [l]
    linarith only [b0,b p (by omega),b q (by omega),b r (by omega),b s (by omega),
      b (p+p) (by omega),b (p+q) (by omega),b (p+r) (by omega),b (q+q) (by omega)]
  · have big (i : ℕ) (hi : h+2 ≤ i) : (3:ℤ)^i ≡ 0 [ZMOD (3:ℤ)^(h+2)] :=
      Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hi)
    have high := ((((big (q+s) (by omega)).mul_left 2).add (big (r+r) (by omega))).add
      ((big (r+s) (by omega)).mul_left 2)).add (big (s+s) (by omega))
    have e₁ : (3:ℤ)^p*3^s=3^h := by rw [←pow_add,hs]
    have e₂ : (3:ℤ)^q*3^r=3^h := by rw [←pow_add,hr]
    have eq : x^2 = l+4*3^h+(2*3^(q+s)+3^(r+r)+2*3^(r+s)+3^(s+s)) := by
      simp only [hx,l,pow_add]
      linear_combination 2*e₁ + 2*e₂
    rw [eq]
    simpa only [mul_zero,add_zero] using high.add_left (l+4*3^h)

lemma collision_signs (h0 : 0 ≤ L) (hL : 8*L < (3:ℤ)^h)
    (he : x^2 ≡ L+4*3^h [ZMOD (3:ℤ)^(h+2)]) :
    sdigit (x^2) (h+1)=1 ∧ sdigit (4*x^2) (h+1)= -1 := by
  constructor
  · rw [sdigit_equiv he (by omega : h+1 < h+2)]
    exact (rounded_digit (z:=L+4*3^h) (v:=1) (k:=h+1)
      (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)).trans (by decide)
  · rw [sdigit_equiv (he.mul_left 4) (by omega : h+1 < h+2)]
    exact (rounded_digit (z:=4*(L+4*3^h)) (v:=5) (k:=h+1)
      (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)).trans (by decide)

theorem no_collision (hj : 2 ≤ J) (hp : 5 ≤ p) (hpq : p+5 ≤ q) (hqr : q+5 ≤ r)
    (hrs : r+5 ≤ s) (hs : p+s=q+r) (ha : 2*s+1 ≤ a)
    (ch : HalfChain a J a e) (hx : lowBlock a e=1+3^p+3^q+3^r+3^s) : False := by
  obtain ⟨L,h0,hL,he⟩ := collision_split hp hpq hqr hrs rfl hs.symm hx
  obtain ⟨h1,h2⟩ := collision_signs h0 hL he
  obtain ⟨sq,_⟩ := power_blocks_with_carry (by omega : 1 ≤ a) (at_low ch.1) ch.2.1
    le_rfl (Z:=middle a e) rfl
  have hz := word_middle (by omega) ch.1 ch.2.1
  have ht : p+s+1 < a-1 := by omega
  have base := (tidy_clean ..).mpr (of_word hz (a-1))
  have up := sdigit_sub base ((tidy_clean ..).mpr (sq 1 (by omega))) ht
  have down := sdigit_sub base ((tidy_clean ..).mpr (sq 2 hj)) ht
  have b₁ := (sq 1 (by omega)).bit_le (p+s+1) ht
  have b₂ : 0 ≤ bit (middle a e+aa 2*(lowBlock a e)^2) (p+s+1) :=
    Int.emod_nonneg _ (by decide)
  rw [add_sub_cancel_left,show aa 1=1 by rfl,one_mul,h1] at up
  rw [add_sub_cancel_left,show aa 2=4 by rfl,h2] at down
  rw [show aa 1=1 by rfl,one_mul] at b₁
  rw [show aa 2=4 by rfl] at b₂
  omega

/-- Every pattern on S occurs and the remaining positive positions are zero.
The exponent may depend on the pattern. -/
def Free (a J : ℕ) (S : Finset ℕ) :=
  0 ∉ S ∧ ∀ T ⊆ S, ∃ e, HalfChain a J a e ∧ onesAt a e=insert 0 T

theorem free_lower (J k a : ℕ) (ha : (24*k^2+3)*(J+1)+2 ≤ a) :
    ∃ S : Finset ℕ, S.card=k ∧ Free a J S := by
  obtain ⟨P,hc,hz,_,h⟩ := independent_positions J k a ha
  refine ⟨P,hc,hz,?_⟩
  intro T ht
  obtain ⟨e,_,he,hp⟩ := h T ht 0
  exact ⟨e,he,hp⟩

lemma exact_marks (ch : HalfChain a J a e) : lowBlock a e=marks (onesAt a e) 3 := by
  have w : Word a (lowBlock a e) := shorten (ch.2.1 0 (by omega)) (by unfold height; omega)
  have u : Word a (marks (onesAt a e) 3) := by
    have sep : Spaced (onesAt a e) id 1 := by
      intro i _ j _ he
      simp only [Erdos406Runs.Intervals.Gap,id_eq]
      omega
    have h := wordSum (n:=a) (f:=fun _ => 1) sep
      (fun _ hi => mem_range.mp (mem_filter.mp hi).1) (fun _ _ => Word.one (by decide))
    simpa only [marks,id_eq,one_mul] using h
  have eq : lowBlock a e ≡ marks (onesAt a e) 3 [ZMOD (3:ℤ)^a] := by
    apply eq_of_bits
    intro i hi
    have h := marked_bits (onesAt a e) i
    rw [show i ∈ onesAt a e ↔ bit (lowBlock a e) i=1 by simp [onesAt,hi]] at h
    have h₁ := w.clean i hi
    have h₂ := u.clean i hi
    have l₁ : 0 ≤ bit (lowBlock a e) i := Int.emod_nonneg _ (by decide)
    have l₂ : 0 ≤ bit (marks (onesAt a e) 3) i := Int.emod_nonneg _ (by decide)
    omega
  unfold Int.ModEq at eq
  rwa [Int.emod_eq_of_lt w.nonneg w.lt,Int.emod_eq_of_lt u.nonneg u.lt] at eq

lemma Free.attain (hf : Free a J S) {T : Finset ℕ} (ht : T ⊆ S) :
    ∃ e, HalfChain a J a e ∧ lowBlock a e=1+marks T 3 := by
  obtain ⟨e,ch,h⟩ := hf.2 T ht
  have hz : 0 ∉ T := fun hh => hf.1 (ht hh)
  refine ⟨e,ch,?_⟩
  rw [exact_marks ch,h,marks,sum_insert hz,pow_zero]
  rfl

lemma Free.limits (hf : Free a J S) (hj : 6 ≤ J) (ha : 6 ≤ a) (hp : p ∈ S) :
    J < p ∧ 2*p+J+1 ≤ a := by
  have h0 : 1 ≤ p := Nat.pos_of_ne_zero fun he => hf.1 (he ▸ hp)
  obtain ⟨e,ch,h⟩ := hf.attain (singleton_subset_iff.mpr hp)
  have eq : lowBlock a e=1+3^p*1 := by simpa [marks] using h
  have hs := second_of_split eq (by decide)
  exact (half_necessary (by omega) hj h0 (min_le_left ..) le_rfl ch hs).resolve_left (by omega)

lemma Free.distance (hf : Free a J S) (hj : 6 ≤ J) (ha : 6 ≤ a)
    (hp : p ∈ S) (hq : q ∈ S) (hlt : p < q) : p+J < q := by
  have h0 := hf.limits hj ha hp
  obtain ⟨e,ch,h⟩ := hf.attain (T:={p,q}) (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption)
  have eq : lowBlock a e = 1+3^p+3^(p+(q-p)) := by
    rw [h,marks,sum_insert (by simp [hlt.ne]),sum_singleton,Nat.add_sub_of_le hlt.le,add_assoc]
  have := three_ones (by omega) hj (min_le_left ..) le_rfl ch (by omega : 1 ≤ p)
    (by omega : 1 ≤ q-p) eq
  omega

lemma Free.four (hf : Free a J S) (hj : 6 ≤ J) (ha : 6 ≤ a)
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hs : s ∈ S)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) : p+s ≠ q+r := by
  have dp := hf.limits hj ha hp
  have ds := hf.limits hj ha hs
  have du := hf.distance hj ha hp hq hpq
  have dv := hf.distance hj ha hq hr hqr
  have dw := hf.distance hj ha hr hs hrs
  obtain ⟨e,ch,h⟩ := hf.attain (T:={p,q,r,s}) (by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption)
  intro eq
  apply no_collision (by omega : 2 ≤ J) (by omega) (by omega) (by omega) (by omega) eq
    (by omega) ch
  rw [h,marks,sum_insert (by simp; omega),sum_insert (by simp; omega),
    sum_insert (by simp; omega),sum_singleton]
  ring



/-- The off-diagonal sums have unique representations up to order. -/
theorem Free.weak_sidon (hf : Free a J S) (hj : 6 ≤ J) (ha : 6 ≤ a)
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hs : s ∈ S)
    (hpq : p < q) (hrs : r < s) (he : p+q=r+s) : p=r ∧ q=s := by
  rcases lt_trichotomy p r with hl|hl|hl
  · exact (hf.four hj ha hp hr hs hq hl hrs (by omega) he).elim
  · omega
  · exact (hf.four hj ha hr hp hq hs hl hpq (by omega) he.symm).elim

def code (J : ℕ) (u : ℕ × ℕ) : ℕ ⊕ ℕ :=
  if u.1=u.2 then .inr u.1
  else .inl (2*(u.1+u.2-(3*J+3)) + if u.1 < u.2 then 0 else 1)

lemma Free.code_injective (hf : Free a J S) (hj : 6 ≤ J) (ha : 6 ≤ a) :
    Set.InjOn (code J) ↑(S ×ˢ S) := by
  rintro ⟨p,q⟩ hu ⟨r,s⟩ hv eq
  obtain ⟨hp,hq⟩ := mem_product.mp hu
  obtain ⟨hr,hs⟩ := mem_product.mp hv
  have dp := hf.limits hj ha hp
  have dr := hf.limits hj ha hr
  have dq := hf.limits hj ha hq
  have ds := hf.limits hj ha hs
  simp only [code] at eq
  split_ifs at eq <;> simp only [Sum.inl.injEq,Sum.inr.injEq] at eq
  all_goals try apply Prod.ext <;> simp only <;> omega
  · have := hf.distance hj ha hp hq (by omega)
    have := hf.distance hj ha hr hs (by omega)
    have := hf.weak_sidon hj ha hp hq hr hs (by omega) (by omega) (by omega)
    exact Prod.ext this.1 this.2
  · have := hf.distance hj ha hq hp (by omega)
    have := hf.distance hj ha hs hr (by omega)
    have := hf.weak_sidon hj ha hq hp hs hr (by omega) (by omega) (by omega)
    exact Prod.ext this.2 this.1



/-- Ordered pairs of different positions are determined by their sum and order. -/
theorem free_upper (hf : Free a J S) (hj : 6 ≤ J) (ha : 6 ≤ a) :
    S.card^2 ≤ 2*(a-(5*J+4))+S.card := by
  have h : Set.MapsTo (code J) ↑(S ×ˢ S) ↑((range (2*(a-(5*J+4)))).disjSum S) := by
    rintro ⟨p,q⟩ hu
    obtain ⟨hp,hq⟩ := mem_product.mp hu
    have dp := hf.limits hj ha hp
    have dq := hf.limits hj ha hq
    simp only [mem_coe,code]
    split
    · exact inr_mem_disjSum.mpr hp
    · rw [inl_mem_disjSum,mem_range]
      split
      · have := hf.distance hj ha hp hq (by omega)
        omega
      · have := hf.distance hj ha hq hp (by omega)
        omega
  have result := card_le_card_of_injOn _ h (hf.code_injective hj ha)
  rwa [card_product,card_disjSum,card_range,←sq] at result

/-- At fixed J the largest freely prescribable support has square-root order. -/
theorem free_bounds (J a : ℕ) (hj : 6 ≤ J) (ha : 6 ≤ a) :
    (∀ k : ℕ, (24*k^2+3)*(J+1)+2 ≤ a → ∃ S : Finset ℕ, S.card=k ∧ Free a J S) ∧
    (∀ S : Finset ℕ, Free a J S → S.card^2 ≤ 2*(a-(5*J+4))+S.card) :=
  ⟨fun k hk => free_lower J k a hk,fun _ hf => free_upper hf hj ha⟩

end Sparse
end Erdos406Runs.Intervals.Long.Gap
