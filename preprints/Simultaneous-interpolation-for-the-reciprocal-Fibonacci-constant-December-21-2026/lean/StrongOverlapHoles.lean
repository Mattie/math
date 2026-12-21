module

public import StrongOverlapEntry
public import LevelOverlapPade

@[expose] public section

noncomputable section
namespace FibFrame.Gates
open Finset Filter Topology
theorem overlap_ramp_quadratic {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hxn : x ≤ a*n) :
    x^2/(2*a) ≤ ∑ y ∈ range n, max 0 (x-a*y) := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero,mul_zero] at hxn
    have : x = 0 := le_antisymm hxn hx
    simp [this]
  | succ n ih =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, sub_zero, max_eq_right hx]
    by_cases hx' : x ≤ a
    · have hsum : 0 ≤ ∑ y ∈ range n, max 0 (x-a*(↑(y+1):ℝ)) :=
        sum_nonneg fun _ _ => le_max_left _ _
      apply (div_le_iff₀ (by positivity : 0 < 2*a)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hx' hx, mul_nonneg ha.le hx, mul_nonneg ha.le hsum]
    · have hxa : 0 ≤ x-a := sub_nonneg.mpr (le_of_not_ge hx')
      have hxan : x-a ≤ a*n := by
        rw [Nat.cast_succ] at hxn
        linarith
      have hp := ih (x-a) hxa hxan
      have hdiff : x^2/(2*a)-(x-a)^2/(2*a) ≤ x := by
        rw [← sub_div]
        apply (div_le_iff₀ (by positivity : 0 < 2*a)).mpr
        nlinarith only [sq_nonneg a]
      have he : ∑ y ∈ range n, max 0 (x-a-a*y) =
          ∑ y ∈ range n, max 0 (x-a*(↑(y+1):ℝ)) := by
        apply sum_congr rfl
        intro i _
        rw [Nat.cast_succ]
        congr 1
        ring
      rw [he] at hp
      linarith


theorem overlap_tax_lower {n t : ℕ} (h : (t:ℝ) ≤ bLevel n 0)
    (hn : bLevel n 0 ≤ negK/2*n) :
    (bLevel n 0-(t:ℝ))^2/negK ≤ tax n t := by
  have h₀ : 0 ≤ bLevel n 0-(t:ℝ) := sub_nonneg.mpr h
  have ht : bLevel n 0-(t:ℝ) ≤ negK/2*n := by
    linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hr := overlap_ramp_quadratic (by norm_num [negK] : 0 < negK/2) n _ h₀ ht
  have hB : bLevel n 0 = ((jetLength n:ℝ)+negCount n)/2 := by
    unfold bLevel
    simp only [Nat.cast_zero,mul_zero,sub_zero]
    rw [max_eq_right (by positivity)]
  have he (y : ℕ) : bLevel n 0-(t:ℝ)-(negK/2)*y ≤ bLevel n y-t := by
    rw [hB]
    unfold bLevel
    have h := le_max_right 0 (((jetLength n:ℝ)+negCount n-negK*y)/2)
    linarith
  convert hr.trans (sum_le_sum (s:=range n) (fun y _ => max_le_max le_rfl (he y))) using 1 <;>
    norm_num [tax,negK]

theorem overlap_left_unused {n s t : ℕ} (hts : t ≤ s) (hs : (s:ℝ) ≤ bLevel n 0)
    (hn : bLevel n 0 ≤ negK/2*n) :
    ((s:ℝ)-t)^2/389 ≤ tax n t-(bLevel n 0-(s:ℝ))^2/negK := by
  have hts' : (t:ℝ) ≤ s := by exact_mod_cast hts
  have hh := overlap_tax_lower (hts'.trans hs) hn
  have h := strong_left_hole_slack hts' hs (by norm_num [negK] : 0 < negK)
    (by norm_num [negK] : negK ≤ 389)
  linarith

theorem overlap_square_hole_packing (S : Finset ℕ) (K : ℕ) (B : ℝ)
    (hS : ∀ s ∈ S, s < K) (hB : (K:ℝ)-1 ≤ B) :
    (S.card:ℝ)^3/3-(S.card:ℝ)^2 ≤ ∑ s ∈ S, (B-(s:ℝ))^2 := by
  classical
  let f (s : ℕ) := K-1-s
  have hf : Set.InjOn f S := by
    intro x hx y hy he
    change K-1-x=K-1-y at he
    have hx' := hS x hx
    have hy' := hS y hy
    omega
  have hcard : (S.image f).card = S.card := card_image_of_injOn hf
  have hp := sum_monotone_prefix (S.image f) (F:=fun y => (y:ℝ)^2)
    (fun x y h => pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 2)
  rw [hcard,sum_image hf] at hp
  have hpoint (s : ℕ) (hs : s ∈ S) : (f s:ℝ)^2 ≤ (B-(s:ℝ))^2 := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
    have H := hS s hs
    have H' : (s:ℝ) ≤ ((K-1:ℕ):ℝ) := by exact_mod_cast (show s ≤ K-1 by omega)
    unfold f
    rw [Nat.cast_sub (show s ≤ K-1 by omega),Nat.cast_sub (show 1 ≤ K by omega),Nat.cast_one]
    linarith
  have hsquares (k : ℕ) : (∑ y ∈ range k, (y:ℝ)^2) =
      (k:ℝ)*((k:ℝ)-1)*(2*(k:ℝ)-1)/6 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  have h₀ := hp.trans (sum_le_sum hpoint)
  rw [hsquares] at h₀
  nlinarith only [h₀,sq_nonneg (S.card:ℝ),Nat.cast_nonneg (α:=ℝ) S.card]

theorem overlap_hole_cubics {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3/4 ≤ x^3+y^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (x-y)) (add_nonneg hx hy)]

end FibFrame.Gates
