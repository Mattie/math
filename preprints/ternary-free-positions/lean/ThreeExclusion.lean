module

public import TopGap

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Erdos406Runs.Restart Erdos406Runs.FirstZeroLow Paired Paired.Balanced

def fastSdigit (z : ℤ) (k : ℕ) : ℤ :=
  low ((z+aa k)/3^k)

def checkSquare (x w : ℤ) (k : ℕ) : Bool :=
  (List.range 7).all fun j => decide (bit (w+aa j*x^2) k ≤ 1)

def checkUpper (x w : ℤ) (k : ℕ) : Bool :=
  let digits := (List.range 7).map fun j => fastSdigit (upperRow j x w 0) (k+1)
  (digits.all fun s => decide (0 ≤ s)) || (digits.all fun s => decide (s ≤ 0))

def threePrefixes (x : ℤ) : ℕ → List ℤ
  | 0 => [0]
  | k+1 => ((threePrefixes x k).flatMap fun w => [w,w+3^k]).filter fun w =>
    checkSquare x w k && checkUpper x w k

def threeCoefficient (d r : ℕ) : ℤ := 1+3^d+3^(d+r)

lemma fastSdigit_eq (x : ℤ) (k : ℕ) :
    fastSdigit x k = sdigit x k := by
  rw [fastSdigit,sdigit,Carry.long_tail_div]

lemma prefix_succ_three (x : ℤ) (k : ℕ) :
    x%3^(k+1) = x%3^k + 3^k*bit x k := by
  rw [bit,pow_succ,Int.emod_def x (3^k*3),Int.emod_def x (3^k),
    Int.emod_def (x/3^k) 3,Int.ediv_ediv_of_nonneg (pos3i k).le]
  ring

private lemma bit_nonneg_three (x : ℤ) (k : ℕ) : 0 ≤ bit x k :=
  Int.emod_nonneg _ (by decide)

private lemma extend_mem_three {ws : List ℤ} {w : ℤ} {k : ℕ}
    (hw : w%3^k ∈ ws) (hb : bit w k ≤ 1) :
    w%3^(k+1) ∈ ws.flatMap fun y => [y,y+3^k] := by
  rw [List.mem_flatMap]
  refine ⟨_,hw,?_⟩
  have hn := bit_nonneg_three w k
  have hd : bit w k = 0 ∨ bit w k = 1 := by omega
  rcases hd with hd | hd <;> simp [prefix_succ_three,hd]

private lemma upper_translate (x Z z : ℤ) (j : ℕ) :
    z + upperRow j x Z 0 = upperRow j x Z z := by
  unfold upperRow
  ring

lemma square_prefix {a k : ℕ} {x Z : ℤ} (hk : k < a-1)
    (sq : ∀ j ≤ 6, CleanTo (a-1) (Z+aa j*x^2)) :
    checkSquare x (Z%3^(k+1)) k = true := by
  simp only [checkSquare,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  intro j hj
  have hm : Z%3^(k+1) ≡ Z [ZMOD (3:ℤ)^(k+1)] := Int.emod_emod ..
  rw [bit_eq (hm.add_right (aa j*x^2)) (by omega : k < k+1)]
  exact (sq j (by omega)).bit_le k hk

lemma upper_prefix {a k : ℕ} {x Z z : ℤ} (hk : k+1 < a)
    (rows : ∀ j ≤ 6, CleanTo a (upperRow j x Z z)) :
    checkUpper x (Z%3^(k+1)) k = true := by
  have cz : CleanTo a z := by
    simpa only [upperRow,show aa 0 = 0 by rfl,show B 0 = 0 by rfl,
      Int.natCast_zero,mul_zero,zero_mul,add_zero] using rows 0 (by decide)
  have hm : Z%3^(k+1) ≡ Z [ZMOD (3:ℤ)^(k+1)] := Int.emod_emod ..
  have hsign (j : ℕ) (hj : j ≤ 6) :
      fastSdigit (upperRow j x (Z%3^(k+1)) 0) (k+1) =
        bit (upperRow j x Z z) (k+1)-bit z (k+1) := by
    rw [fastSdigit_eq]
    have h := sdigit_sub ((tidy_clean ..).mpr cz) ((tidy_clean ..).mpr (rows j hj)) hk
    rw [← upper_translate,add_sub_cancel_left] at h
    have hp' : upperRow j x (Z%3^(k+1)) 0 ≡ upperRow j x Z 0
        [ZMOD (3:ℤ)^(k+2)] := by
      obtain ⟨q,hq⟩ := hm.dvd
      apply Int.modEq_of_dvd
      refine ⟨2*aa j*x*q,?_⟩
      calc
        upperRow j x Z 0 - upperRow j x (Z%3^(k+1)) 0 =
            (6*aa j*x)*(Z-Z%3^(k+1)) := by unfold upperRow; ring
        _ = (3:ℤ)^(k+2)*(2*aa j*x*q) := by rw [hq,pow_succ]; ring
    rw [sdigit_equiv hp' (by omega : k+1 < k+2)]
    simpa only [upper_translate] using h
  simp only [checkUpper,List.all_eq_true,List.mem_range,List.all_map,Function.comp_apply,
    Bool.or_eq_true,decide_eq_true_eq]
  by_cases hz : bit z (k+1) = 0
  · left
    intro j hj
    rw [hsign j (by omega),hz,sub_zero]
    exact bit_nonneg_three _ _
  · right
    intro j hj
    rw [hsign j (by omega)]
    have h₁ := cz.bit_le (k+1) hk
    have h₂ := bit_nonneg_three z (k+1)
    have h₃ := (rows j (by omega)).bit_le (k+1) hk
    omega

private lemma mem_three_prefix {a : ℕ} {x Z z : ℤ}
    (sq : ∀ j ≤ 6, CleanTo (a-1) (Z+aa j*x^2))
    (rows : ∀ j ≤ 6, CleanTo a (upperRow j x Z z))
    (k : ℕ) (hk : k ≤ a-1) : Z%3^k ∈ threePrefixes x k := by
  have cZ : CleanTo (a-1) Z := by
    simpa only [show aa 0 = 0 by rfl,zero_mul,add_zero] using sq 0 (by decide)
  induction k with
  | zero => simp [threePrefixes]
  | succ k ih =>
    rw [threePrefixes,List.mem_filter]
    refine ⟨extend_mem_three (ih (by omega)) (cZ.bit_le k (by omega)),?_⟩
    rw [Bool.and_eq_true]
    exact ⟨square_prefix (a := a) (k := k) (by omega) sq,upper_prefix (a := a) (k := k) (by omega) rows⟩

/-- Every compatible pair of clean blocks contributes a prefix to the finite search. -/
theorem three_exclusion_from_empty {a d r : ℕ} {Z z : ℤ}
    (ha : 2*(d+r)+7 ≤ a)
    (sq : ∀ j ≤ 6, CleanTo (a-1) (Z+aa j*(1+3^d+3^(d+r))^2))
    (rows : ∀ j ≤ 6, CleanTo a (upperRow j (1+3^d+3^(d+r)) Z z))
    (exhausted : threePrefixes (threeCoefficient d r) (2*(d+r)+6) = []) : False := by
  have hw := mem_three_prefix sq rows (2*(d+r)+6) (by omega)
  change Z%3^(2*(d+r)+6) ∈ threePrefixes (threeCoefficient d r) (2*(d+r)+6) at hw
  rw [exhausted] at hw
  exact List.not_mem_nil hw

end Erdos406Runs.Intervals.Long.Gap



