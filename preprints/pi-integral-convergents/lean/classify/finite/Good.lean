module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import classify.finite.Span
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace PiIntegral.Bulk

def Rows (R : ℕ → ℕ) (i j N : ℕ) : Prop :=
  ∀ k, i ≤ k → k ≤ j → R k ∣ N

theorem singleton {R : ℕ → ℕ} (k : ℕ) : Rows R k k (R k) := by
  intro x hx hx'
  obtain rfl := le_antisymm hx hx'
  exact dvd_refl _

theorem extend {R : ℕ → ℕ} {i j N : ℕ} (h : Rows R i j N) :
    Rows R i (j+1) (N * R (j+1)) := by
  intro k hk hk'
  rcases Nat.eq_or_lt_of_le hk' with rfl | h'
  · exact dvd_mul_left _ _
  · exact dvd_mul_of_dvd_left (h k hk (by omega)) _

def Good (R : ℕ → ℕ) (lo hi l h w : ℕ) : Prop :=
  ∀ L, lo ≤ L → L ≤ hi → ∃ s : Finset ℕ,
    (∀ p ∈ s, l ≤ p ∧ p < h ∧ p.Prime ∧ 2 < p ∧ p ≤ L ∧ L < p*p ∧ ¬p ∣ R (L/p)) ∧
    2^w ≤ (∏ p ∈ s, p)^4

theorem useSpan {R : ℕ → ℕ} {i j N l h P : ℕ}
    (hs : Span l h P) (hr : Rows R i j N) (lo hi w : ℕ)
    (hv : 2 < l ∧ h ≤ lo+1 ∧ hi < l*l ∧ i*(h-1) ≤ lo ∧ hi < (j+1)*l ∧
      2^w * Nat.gcd P N ^ 4 ≤ P^4) : Good R lo hi l h w := by
  intro L hlo hhi
  obtain ⟨hl,hh,h2,hm,hn,hsize⟩ := hv
  obtain ⟨s,hs,hP⟩ := hs
  let f := fun p : ℕ => ¬p ∣ N
  refine ⟨s.filter f, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp,hN⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlp,hph,hprime⟩ := hs p hp
    have hlow := Nat.mul_le_mul_left i (show p ≤ h-1 by omega)
    have hupp := Nat.mul_le_mul_left (j+1) hlp
    have hsq := Nat.mul_le_mul hlp hlp
    refine ⟨hlp,hph,hprime,by omega,by omega,by omega,?_⟩
    exact fun hd => hN (hd.trans (hr (L/p)
      ((Nat.le_div_iff_mul_le hprime.pos).mpr (by omega))
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hprime.pos).mpr (hhi.trans_lt (hn.trans_le hupp))))))
  · let t := s.filter (fun p => ¬f p)
    let Q := ∏ p ∈ s.filter f, p
    let D := ∏ p ∈ t, p
    have hp : Q * D = P := (Finset.prod_filter_mul_prod_filter_not s f id).trans hP
    have hd : D ∣ N := by
      by_cases hz : N = 0
      · rw [hz]; exact dvd_zero _
      have ht : t ⊆ N.primeFactors := by
        intro p h
        obtain ⟨hp,hd⟩ := Finset.mem_filter.mp h
        exact Nat.mem_primeFactors.mpr ⟨(hs p hp).2.2,not_not.mp hd,hz⟩
      exact (Finset.prod_dvd_prod_of_subset _ _ id ht).trans (Nat.prod_primeFactors_dvd N)
    have hpD : 0 < D := Finset.prod_pos fun p h => (hs p (Finset.mem_filter.mp h).1).2.2.pos
    have hdP : D ∣ P := hp ▸ dvd_mul_left D Q
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left N (show 0 < P by
      rw [← hP]; exact Finset.prod_pos fun p h => (hs p h).2.2.pos)) (Nat.dvd_gcd hdP hd)
    have hm : 2^w * D^4 ≤ (Q*D)^4 := by
        rw [hp]; exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 4)).trans hsize
    rw [mul_pow] at hm
    exact Nat.le_of_mul_le_mul_right hm (pow_pos hpD 4)

theorem join {R : ℕ → ℕ} {lo hi l m n h w u : ℕ}
    (a : Good R lo hi l m w) (b : Good R lo hi n h u) (hm : l ≤ m ∧ m ≤ n ∧ n ≤ h) :
    Good R lo hi l h (w+u) := by
  intro L h₁ h₂
  obtain ⟨s,hs,hw⟩ := a L h₁ h₂
  obtain ⟨t,ht,hu⟩ := b L h₁ h₂
  have hd : Disjoint s t := Finset.disjoint_left.mpr fun p hp hp' =>
    (not_lt_of_ge (hm.2.1.trans (ht p hp').1)) (hs p hp).2.1
  refine ⟨s ∪ t, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hl,hp',hrest⟩ := hs p hp
      exact ⟨hl,by omega,hrest⟩
    · obtain ⟨hn,hh,hrest⟩ := ht p hp
      exact ⟨by omega,hh,hrest⟩
  · rw [Finset.prod_union hd, pow_add, mul_pow]
    exact Nat.mul_le_mul hw hu

end PiIntegral.Bulk

namespace PiIntegral.Bulk

def Cover (R : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ L, lo ≤ L → L ≤ hi → ∃ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ 2 < p ∧ p ≤ L ∧ L < p*p ∧ ¬p ∣ R (L/p)) ∧
    (4*(L:ℝ))^2*(L+1)*(1891/1000:ℝ)^(3*L) < 2*((∏ p ∈ s, p : ℕ):ℝ)^2

theorem finish {R : ℕ → ℕ} {lo hi l h w : ℕ} (hg : Good R lo hi l h w)
    (k : ℕ) (hk : (4*hi)^2*(hi+1) < 2^k ∧ 50*k+138*hi ≤ 25*(2+w)) :
    Cover R lo hi := by
  intro L hlo hhi
  obtain ⟨s,hs,hw⟩ := hg L hlo hhi
  refine ⟨s, fun p hp => (hs p hp).2.2, ?_⟩
  have hpoly : (4*(L:ℝ))^2*(L+1) < 2^k := by
    exact_mod_cast (show (4*L)^2*(L+1) < 2^k from
      lt_of_le_of_lt (by gcongr) hk.1)
  have hexp : (1891/1000:ℝ)^(3*25) ≤ 2^69 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast (show (1891:ℕ)^(3*25) ≤ 2^69*1000^(3*25) by decide +kernel)
  have hpow : (2^k * (1891/1000:ℝ)^(3*L))^2 ≤ 2^(2+w) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    apply le_of_pow_le_pow_left₀ (by decide : (25:ℕ) ≠ 0) (by positivity)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 3*L*2*25 = 3*25*(2*L) by omega,
        pow_mul (1891/1000:ℝ)]
    calc
      _ ≤ (2:ℝ)^(k*2*25) * (2^69)^(2*L) := by gcongr
      _ = 2^(k*2*25 + 69*(2*L)) := by rw [← pow_mul, pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_lt_mul_of_pos_right hpoly (by positivity : 0 < (1891/1000:ℝ)^(3*L))).trans_le
    ?_
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  refine hpow.trans ?_
  rw [pow_add, mul_pow, ← pow_mul]
  have hw' : (2:ℝ)^w ≤ ((∏ p ∈ s, p : ℕ):ℝ)^4 := by exact_mod_cast hw
  gcongr

theorem merge {R : ℕ → ℕ} {l m n h : ℕ} (a : Cover R l m) (b : Cover R n h)
    (hm : n ≤ m+1) : Cover R l h := by
  intro L hL hh
  by_cases h : L ≤ m
  · exact a L hL h
  · exact b L (by omega) hh

end PiIntegral.Bulk
