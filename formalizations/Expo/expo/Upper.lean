module

public import Normalize
public import Residues
public import FiniteBound

@[expose] public section

/-!
# From exponential polynomials to uniform bounds

Each term at frequency x i has the polynomial multiplier with coefficients
w h i / h! for h < d i. Frequencies may coincide, and vanishing top
coefficients are allowed. This parameterizes order at most n.
-/

open Polynomial Finset

namespace Expo

open Recurrence Winner Ball

noncomputable section

/-- Attainable counts of geometric zeros, including smaller finite subcounts.
The zero function is excluded by its divided-power coefficients. -/
def counts (K : Type*) [NontriviallyNormedField K] (ρ : ℝ) (n : ℕ)
    (allowed : K → Prop) : Set ℕ :=
  {k | ∃ (U : Finset ℕ) (d : ℕ → ℕ) (x : ℕ → K) (w : ℕ → ℕ → K),
    (∑ i ∈ U, d i) ≤ n ∧ (∀ i ∈ U, ‖x i‖ ≤ 1 ∧ allowed (x i)) ∧
    (∃ j, Moments.hasseRow U d x w j ≠ 0) ∧
    k ∈ Strassmann.openCounts (series (Moments.hasseRow U d x w)) ρ}

namespace Upper

variable {p n b m : ℕ} {ρ : ℝ}
  {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem polynomial {R : Type*} [CommRing R] [Nontrivial R] (l : List R) :
    (l.map (fun x => X - C x)).prod.Monic ∧
    (l.map (fun x => X - C x)).prod.natDegree = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    refine ⟨(monic_X_sub_C x).mul ih.1, ?_⟩
    rw [(monic_X_sub_C x).natDegree_mul ih.1, natDegree_X_sub_C, ih.2]
    simp [Nat.add_comm]

/-- Common reduction for every restriction on the integral frequencies. -/
theorem normalize {allowed : K → Prop} (U : Finset ℕ) (d : ℕ → ℕ)
    (x : ℕ → K) (w : ℕ → ℕ → K)
    (hd : (∑ i ∈ U, d i) ≤ n) (hx : ∀ i ∈ U, ‖x i‖ ≤ 1 ∧ allowed (x i))
    (hne : ∃ j, Moments.hasseRow U d x w j ≠ 0) :
    ∃ (l : List (integers K)) (B : ℕ → integers K) (c : K),
      l.length ≤ n ∧ (∀ a ∈ l, allowed (a : K)) ∧ c ≠ 0 ∧
      (∀ j, Moments.hasseRow U d x w j = c * (B j : K)) ∧
      (∃ i < n, ‖(B i : K)‖ = 1) ∧
      Endpoint.Recurs (functional B) (l.map (fun a => X - C a)).prod := by
  classical
  let y (i : ℕ) : integers K := if hi : i ∈ U then ⟨x i, (hx i hi).1⟩ else 0
  have hy (i : ℕ) (hi : i ∈ U) : (y i : K) = x i := by simp [y, hi]
  let l := Recurrence.roots U d y
  have hl : l.length ≤ n := by simpa [l, roots_length] using hd
  let P := (l.map (fun a => X - C a)).prod
  have hp : P.map (integers K).subtype = ∏ i ∈ U, (X - C (x i)) ^ d i := by
    rw [show P = ∏ i ∈ U, (X - C (y i)) ^ d i from roots_prod U d y, Polynomial.map_prod]
    refine prod_congr rfl fun i hi => ?_
    rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, Subring.subtype_apply, hy i hi]
  have ha : Endpoint.Recurs (functional (Moments.hasseRow U d x w))
      (P.map (integers K).subtype) := by
    rw [hp]
    exact hasse_recurs U d x w
  obtain ⟨c,B,hc,he,⟨i,hi,hui⟩,hr⟩ := Normalize.exists_normalized (integers K).subtype
    (integers K).subtype_injective (full K) _ hne P (polynomial l).1 (polynomial l).2 ha
  refine ⟨l,B,c,hl,?_,hc,he,⟨i,hi.trans_le hl,hui⟩,hr⟩
  intro a h
  obtain ⟨j,hj,hja⟩ := List.mem_flatMap.mp h
  have hj' := mem_toList.mp hj
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hja
  rw [hy j hj']
  exact (hx j hj').2

variable [IsAlgClosed K] [CompleteSpace K] [CharZero K]

/-- Each attainable subcount is bounded by the same leading index. -/
theorem normalized_count (hp : p.Prime) (hn : 2 ≤ n)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖)
    {allowed : K → Prop} (h : m ∈ counts K ρ n allowed) :
    ∃ (l : List (integers K)) (B : ℕ → integers K) (k : ℕ),
      l.length ≤ n ∧ (∀ a ∈ l, allowed (a : K)) ∧
      Endpoint.Recurs (functional B) (l.map (fun a => X - C a)).prod ∧
      (∃ i < n, ‖(B i : K)‖ = 1) ∧ Wins p ρ (fun i => (B i : K)) k ∧
      m ≤ k ∧ k ≤ p ^ (n - 2) := by
  obtain ⟨U,d,x,w,hd,hx,hne,hm⟩ := h
  obtain ⟨l,B,c,hl,hx',hc,he,hu,hrec⟩ := normalize U d x w hd hx hne
  have hnB : ∃ j, B j ≠ 0 := by
    obtain ⟨j,_,hj⟩ := hu
    exact ⟨j, fun h => by simp [h] at hj⟩
  obtain ⟨k,hk,hw⟩ := exists_winner hp hn hr hr1 hrad B hnB l hl hrec
  have hcnt := (hw.scale hc he).count hp hr hr1 hrad
  exact ⟨l,B,k,hl,hx',hrec,hu,hw,hcnt.2 hm,hk⟩

theorem unrestricted (hp : p.Prime) (hn : 2 ≤ n)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖)
    {allowed : K → Prop} (h : m ∈ counts K ρ n allowed) :
    m ≤ p ^ (n - 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,hm,hk⟩ := normalized_count hp hn hr hr1 hrad h
  exact hm.trans hk

theorem split (hp : p.Prime) (hn : n ≤ p) (hb : 1 ≤ b)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖)
    (hlo : Triangle.T (b + 1) ≤ n) (hhi : n < Triangle.T (b + 2))
    {allowed : K → Prop} (ha : ∀ x, allowed x → Residues.RationalResidue p x)
    (h : m ∈ counts K ρ n allowed) : m ≤ b * p + Triangle.bonus n b := by
  have h2 : 2 ≤ n := le_trans (show 2 ≤ Triangle.T 2 by decide)
    ((Triangle.T_mono (show 2 ≤ b+1 by omega)).trans hlo)
  obtain ⟨l,B,k,hl,hres,hrec,hu,hw,hm,_⟩ := normalized_count hp h2 hr hr1 hrad h
  exact hm.trans (Residues.bound hp hn hb hr hr1 hrad l hl
    (fun a h' => ha _ (hres a h')) hrec hu hw hlo hhi)

end Upper
end
end Expo
