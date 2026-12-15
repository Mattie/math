module

public import Winner
public import Split
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

/-!
# The split upper bound for an integral recurrence

The coefficient ring of the reduced recurrence is the quotient by the strict
cut at the leading derivative. It is allowed to have nilpotents. In particular
the original derivative values need not have integral valuation.
-/

open Polynomial Finset

namespace Expo.Residues

open Recurrence Winner Ball

variable {p n b m : ℕ}

theorem group_factors {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (roots : List R) (h : ∀ a ∈ roots, ∃ i < p, φ a = i) :
    ∃ d : ℕ → ℕ, (∑ i ∈ range p, d i) = roots.length ∧
      ((roots.map (fun a => X - C a)).prod : R[X]).map φ =
        ∏ i ∈ range p, (X - C (i : S)) ^ d i := by
  induction roots with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨j,hj,ha⟩ := h a (List.mem_cons_self ..)
    obtain ⟨d,hd,he⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨fun i => (if i = j then 1 else 0) + d i, ?_, ?_⟩
    · rw [sum_add_distrib, hd]
      simp [hj, Nat.add_comm]
    · rw [List.map_cons, List.prod_cons, Polynomial.map_mul, Polynomial.map_sub,
        map_X, map_C, ha, he]
      simp only [pow_add, prod_mul_distrib]
      congr 1
      simp [hj]

theorem nat_units (S : Type*) [CommRing S] [CharP S p] (hp : p.Prime) :
    ∀ i ∈ range p, ∀ j ∈ range p, i ≠ j → IsUnit ((i : S) - j) := by
  have aux (i j : ℕ) (hi : i < p) (hji : j < i) : IsUnit ((i : S) - j) := by
    rw [← Nat.cast_sub hji.le]
    exact (CharP.isUnit_natCast_iff hp).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · simpa using (aux j i (mem_range.mp hj) h).neg
  · exact aux i j (mem_range.mp hi) h

theorem detects_bound {R S : Type*} [CommRing R] [CommRing S] [CharP S p]
    (hp : p.Prime) (hn : n ≤ p) (φ : R →+* S)
    (roots : List R) (hlen : roots.length ≤ n)
    (hres : ∀ a ∈ roots, ∃ i < p, φ a = i) {B : ℕ → R}
    (hrec : Endpoint.Recurs (functional B) (roots.map (fun x => X - C x)).prod)
    (h : Split.Detects p (φ ∘ B) m) (hs : (Nat.digits p m).sum < p)
    (hlo : Triangle.T (b + 1) ≤ n) (hhi : n < Triangle.T (b + 2)) :
    m ≤ b * p + Triangle.bonus n b := by
  obtain ⟨d,hd,he⟩ := group_factors φ roots hres
  have hsum := hd.le.trans hlen
  have ha := recurs_map φ hrec
  rw [he] at ha
  have hfix (i : ℕ) (_ : i ∈ range p) : (i : S) ^ p = i := by
    let : Fact p.Prime := ⟨hp⟩
    exact map_natCast (frobenius S p) i
  have hm (i) (hi : i ∈ range p) : d i ≤ p :=
    le_trans (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi) (hsum.trans hn)
  apply Split.bound hp (range p) d (fun i => (i : S)) (functional (φ ∘ B)) hm hfix
    (nat_units S hp) ha hsum _ hs hlo hhi
  simpa only [functional_pow] using h

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {ρ : ℝ} {B : ℕ → integers K}

/-- An initial unit forces every later winner to beat p in norm. -/
theorem precision (hn : n ≤ p) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hrad : ρ ^ (p - 1) = ‖(p : K)‖) (hm : n ≤ m)
    (hu : ∃ i < n, ‖(B i : K)‖ = 1)
    (h : Wins p ρ (fun i => (B i : K)) m) :
    ‖(p : K)‖ < ‖(B m : K)‖ ∧ (Nat.digits p m).sum < p := by
  obtain ⟨i,hi,hui⟩ := hu
  have hlt := h.2.1 i (hi.trans_le hm)
  simp only [weight, hui, mul_one] at hlt
  have hs : (Nat.digits p i).sum ≤ p-1 :=
    (Nat.digit_sum_le p i).trans (by omega)
  have hl := lt_of_le_of_lt (pow_le_pow_of_le_one hr.le hr1.le hs) hlt
  constructor
  · rw [← hrad]
    exact hl.trans_le (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ hr.le hr1.le))
  · have h' := hl.trans_le (mul_le_of_le_one_right (pow_nonneg hr.le _) (le_one _))
    have := (pow_lt_pow_iff_right_of_lt_one₀ hr hr1).mp h'
    omega

/-- Passing to this strict cut preserves the winning row and kills every
row of smaller digit sum, as well as all numerical predecessors of equal sum. -/
theorem reduces (hr : 0 < ρ) (hr1 : ρ < 1)
    (h : Wins p ρ (fun i => (B i : K)) m)
    (hc : 0 < ‖(B m : K)‖) :
    Split.Detects p (Ideal.Quotient.mk (cut K hc) ∘ B) m := by
  simp only [Split.Detects, Function.comp_apply, ne_eq, Ideal.Quotient.eq_zero_iff_mem,
    cut_mem, lt_self_iff_false, not_false_eq_true, true_and]
  intro j hj
  apply lt_of_mul_lt_mul_left _ (pow_nonneg hr.le (Nat.digits p j).sum)
  rcases hj with hj | ⟨he,hj⟩
  · exact (h.2.2 j).trans_lt (mul_lt_mul_of_pos_right
      ((pow_lt_pow_iff_right_of_lt_one₀ hr hr1).mpr hj) hc)
  · rw [he]
    simpa only [weight, he] using h.2.1 j hj

/-- A split residue means membership in a rational residue class modulo p
itself, not only modulo the maximal ideal. -/
def RationalResidue (p : ℕ) (a : K) : Prop :=
  ∃ i < p, ‖a - (i : K)‖ ≤ ‖(p : K)‖

theorem bound (hp : p.Prime) (hn : n ≤ p) (hb : 1 ≤ b)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖)
    (roots : List (integers K)) (hlen : roots.length ≤ n)
    (hres : ∀ a ∈ roots, RationalResidue p (a : K))
    (hrec : Endpoint.Recurs (functional B) (roots.map (fun x => X - C x)).prod)
    (hu : ∃ i < n, ‖(B i : K)‖ = 1)
    (h : Wins p ρ (fun i => (B i : K)) m)
    (hlo : Triangle.T (b + 1) ≤ n) (hhi : n < Triangle.T (b + 2)) :
    m ≤ b * p + Triangle.bonus n b := by
  rcases lt_or_ge m n with hm | hm
  · have := Nat.mul_le_mul_right p hb
    rw [Nat.one_mul] at this
    omega
  obtain ⟨hpm,hs⟩ := precision hn hr hr1 hrad hm hu h
  have hc := (norm_nonneg _).trans_lt hpm
  let I := cut K hc
  let φ := Ideal.Quotient.mk I
  have : Nontrivial (integers K ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (cut_proper hc (le_one _))
  have hp0 : (p : integers K ⧸ I) = 0 := by
    rw [← map_natCast φ, Ideal.Quotient.eq_zero_iff_mem]
    change ‖(integers K).subtype (p : integers K)‖ < _
    rwa [map_natCast]
  have : CharP (integers K ⧸ I) p := by
    rw [← CharP.ringChar_of_prime_eq_zero hp hp0]
    infer_instance
  have hf (a) (ha : a ∈ roots) : ∃ i < p, φ a = i := by
    obtain ⟨i,hi,he⟩ := hres a ha
    refine ⟨i,hi,?_⟩
    rw [← map_natCast φ, Ideal.Quotient.eq]
    change ‖(integers K).subtype (a - (i : integers K))‖ < _
    rw [map_sub, map_natCast]
    exact he.trans_lt hpm
  exact detects_bound hp hn φ roots hlen hf hrec (reduces hr hr1 h hc) hs hlo hhi

end Expo.Residues
