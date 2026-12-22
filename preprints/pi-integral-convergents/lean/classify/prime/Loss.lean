module

public import classify.prime.Bulk
public import classify.Bound

@[expose] public section

noncomputable section
namespace PiFractions
open Finset Real PiIntegral Polynomial

private def pairAt (A b p : ℕ) := (A/p, 2*b/p)
private def total (r : ℕ × ℕ) := r.1 + r.2

private lemma pair_inj (A b : ℕ) (u : Finset ℕ) (hp : ∀ p ∈ u, 0 < p) :
    Set.InjOn total ↑(u.image (pairAt A b)) := by
  intro x hx y hy h
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hy
  simp only [pairAt, total, Prod.mk.injEq] at h ⊢
  rcases le_total p q with h' | h'
  · have ha := Nat.div_le_div_left (a := A) h' (hp p hp')
    have hb := Nat.div_le_div_left (a := 2*b) h' (hp p hp')
    omega
  · have ha := Nat.div_le_div_left (a := A) h' (hp q hq')
    have hb := Nat.div_le_div_left (a := 2*b) h' (hp q hq')
    omega

set_option exponentiation.threshold 14624 in
private lemma charge (A b : ℕ) (u : Finset ℕ)
    (hp : ∀ p ∈ u, Nat.Prime p)
    (hk : ∀ p ∈ u, total (pairAt A b p) ∈ Icc 1 64)
    (hd : ∀ p ∈ u, p ∣ fastNum (A/p) (2*b/p)) :
    (∏ p ∈ u, p) ≤ 2^14624 := by
  let v := u.image (pairAt A b)
  have hv (r : ℕ × ℕ) (hr : r ∈ v) : total r ∈ Icc 1 64 := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hr
    exact hk p hp'
  have hn (r : ℕ × ℕ) (hr : r ∈ v) :
      0 < fastNum r.1 r.2 ∧ fastNum r.1 r.2 ≤ 2^(7*total r + 1) :=
    fast_bound _ _ (mem_Icc.mp (hv r hr)).1 (mem_Icc.mp (hv r hr)).2
  have he : ∑ r ∈ v, (7 * total r + 1) ≤ 14624 := by
    have hs : v.image total ⊆ Icc 1 64 := by
      intro k hk'
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hk'
      exact hv r hr
    have hinj : Set.InjOn total ↑v := pair_inj A b u (fun p hp' => (hp p hp').pos)
    calc
      _ = ∑ k ∈ v.image total, (7*k+1) := (sum_image hinj).symm
      _ ≤ ∑ k ∈ Icc 1 64, (7*k+1) := sum_le_sum_of_subset_of_nonneg hs (by intros; omega)
      _ = 14624 := by decide +kernel
  calc
    _ ≤ ∏ r ∈ v, fastNum r.1 r.2 := by
      apply Nat.le_of_dvd (prod_pos fun r hr => (hn r hr).1)
      apply Finset.prod_primes_dvd _ (fun p hp' => (hp p hp').prime)
      intro p hp'
      exact dvd_trans (hd p hp') (dvd_prod_of_mem (fun r : ℕ × ℕ => fastNum r.1 r.2)
        (show pairAt A b p ∈ v from mem_image_of_mem _ hp'))
    _ ≤ ∏ r ∈ v, 2^(7*total r + 1) := prod_le_prod fun r hr => (hn r hr).2
    _ = 2 ^ ∑ r ∈ v, (7*total r + 1) := prod_pow_eq_pow_sum _ _ _
    _ ≤ 2^14624 := Nat.pow_le_pow_right (by decide) he

theorem good_set {A b : ℕ} (hL : 4000000 ≤ A+2*b) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Good A b p) ∧
      Chebyshev.theta ((A+2*b:ℕ):ℝ) - Chebyshev.theta (((A+2*b:ℕ):ℝ)/65) ≤
        Real.log ((∏ p ∈ s, p : ℕ):ℝ) + 12000 := by
  classical
  let L := A+2*b
  let t := Nat.primesLE L \ Nat.primesLE (L/65)
  let s := t.filter (Good A b)
  let u := t \ s
  have hL' : 4000000 ≤ L := hL
  have ht (p : ℕ) (h : p ∈ t) : Nat.Prime p ∧ p ≤ L ∧ L < 65*p ∧ 2 < p ∧ L < p*p := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp h1
    have hh : L/65 < p := lt_of_not_ge fun he => h2 (Nat.mem_primesLE.mpr ⟨he,hp⟩)
    have hsmall : 65 ≤ p := by omega
    refine ⟨hp, hle, by omega, by omega, ?_⟩
    exact lt_of_lt_of_le (by omega : L < 65*p) (Nat.mul_le_mul_right p hsmall)
  have hu (p : ℕ) (h : p ∈ u) :
      A%p + (2*b)%p < p ∧ (p:ℤ) ∣ (compressedIntegral (A/p) (2*b/p)).num := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨hp,hle,_,h2p,hsq⟩ := ht p h1
    by_contra hh
    exact h2 (mem_filter.mpr ⟨h1,hp,h2p,hle,hsq,fun hc hd => hh ⟨hc,hd⟩⟩)
  have hp (p : ℕ) (h : p ∈ u) : Nat.Prime p := (ht p (mem_sdiff.mp h).1).1
  have hk (p : ℕ) (h : p ∈ u) : total (pairAt A b p) ∈ Icc 1 64 := by
    obtain ⟨hp',hle,hsm,_,_⟩ := ht p (mem_sdiff.mp h).1
    change A/p + 2*b/p ∈ Icc 1 64
    rw [← Nat.add_div_eq_of_add_mod_lt (hu p h).1]
    exact mem_Icc.mpr ⟨Nat.div_pos hle hp'.pos,
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp'.pos).mpr hsm)⟩
  have hd (p : ℕ) (h : p ∈ u) : p ∣ fastNum (A/p) (2*b/p) :=
    dvd_trans (Int.natCast_dvd.mp (hu p h).2) (num_dvd_fastNum _ _)
  have hbound := charge A b u hp hk hd
  have hpos : 0 < ∏ p ∈ u, p := prod_pos fun p h => (hp p h).pos
  have hlog := log_le_log (Nat.cast_pos.mpr hpos : (0:ℝ) < (∏ p ∈ u, p : ℕ))
    (show ((∏ p ∈ u, p : ℕ):ℝ) ≤ (2:ℝ)^14624 by exact_mod_cast hbound)
  rw [log_pow, Nat.cast_prod, log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero)] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hbad : ∑ p ∈ u, log (p:ℝ) ≤ 12000 := by linarith [Real.log_two_lt_d9]
  have hs : s ⊆ t := filter_subset _ _
  have hsub : Nat.primesLE (L/65) ⊆ Nat.primesLE L := by
    intro p h
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.div_le_self _ _),hp'⟩
  refine ⟨s, fun p h => (mem_filter.mp h).2, ?_⟩
  change Chebyshev.theta (L:ℝ) - Chebyshev.theta ((L:ℝ)/65) ≤ _
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE,
    show (65:ℝ) = ((65:ℕ):ℝ) by norm_num, Nat.floor_div_natCast, Nat.floor_natCast,
    Nat.cast_prod, log_prod (fun p h => by exact_mod_cast (ht p (hs h)).1.ne_zero)]
  have h₁ := sum_sdiff (f := fun p : ℕ => log (p:ℝ)) hsub
  have h₂ := sum_sdiff (f := fun p : ℕ => log (p:ℝ)) hs
  linarith

theorem large_degree {A b : ℕ} {S : ℤ[X]} {c : ℤ} (hL : 4000000 ≤ A+2*b)
    (eq : X^A*(1-X)^(2*b) = (1+X^2)*S + C c) :
    let r := fraction (A+2*b) S.coeff c
    exp (((A+2*b:ℕ):ℝ)/100) < (r.den:ℝ)^2 * |π - (r:ℝ)| :=
  exp_lower hL eq (good_set hL)

end PiFractions
