module

public import GapSquare

@[expose] public section

/-! The last four columns. We use square rows 0,1,2,d and cubic rows 0,1,2,d-1.
There is no need to infer the fifth low digit of u from the first four. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long.Gap
open Erdos406Runs.Witness Paired

private def words : ℕ → List ℤ
  | 0 => [0]
  | n+1 => (words n).flatMap fun t => [3*t,3*t+1]

private lemma listed {n : ℕ} {x : ℤ} (h : CleanTo n x) : x%3^n ∈ words n := by
  rw [←tidy_clean] at h
  induction n generalizing x with
  | zero => simp [words]
  | succ n ih =>
    rw [tidy] at h
    rw [words,List.mem_flatMap]
    refine ⟨(x/3)%3^n,ih h.2,?_⟩
    have split : x % 3^(n+1) = x%3 + 3*((x/3)%3^n) := by
      rw [pow_succ',Int.emod_def,Int.emod_def,Int.emod_def,Int.ediv_ediv_of_nonneg (by decide)]
      ring
    rw [split]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

private def ok : ℕ → ℤ → Bool
  | 0, _ => true
  | n+1, x => decide (x%3 ≤ 1) && ok n (x/3)

private lemma test {n : ℕ} {x : ℤ} (h : CleanTo n x) : ok n x = true := by
  rw [←tidy_clean] at h
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [tidy] at h
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨h.1,ih h.2⟩

private def survives (W T : ℤ) : Bool :=
  let D := T-41
  ok 3 (W/9+D) && ok 4 (W/3+1+D) && ok 4 (W+4+D) &&
    (words 4).any fun V =>
      ok 4 (V+40+240*D) && ok 4 (V+W+9+6*D) &&
        (List.range 7).any fun r => ok 4 (V+12*W+108+24*D+r)

set_option maxHeartbeats 1000000 in
private theorem empty :
    ((words 5).any fun W => (words 4).any (survives W)) = false := by decide +kernel

private lemma test3 {x y : ℤ} (h : CleanTo 3 x) (e : x%27=y%27) :
    ok 3 y = true := test (clean_congr h e)

private lemma test4 {x y : ℤ} (h : CleanTo 4 x) (e : x%81=y%81) :
    ok 4 y = true := test (clean_congr h e)

theorem terminal {W D V r : ℤ} (hw : CleanTo 5 W) (hz : CleanTo 3 (W/9+D))
    (hd : CleanTo 4 (41+D)) (h1 : CleanTo 4 (W/3+1+D)) (h2 : CleanTo 4 (W+4+D))
    (hv : CleanTo 4 V) (hl : CleanTo 4 (V+40+240*D))
    (ha : CleanTo 4 (V+W+9+6*D)) (hb : CleanTo 4 (V+12*W+108+24*D+r))
    (hr : 0 ≤ r) (hr' : r ≤ 6) : False := by
  have he := empty
  rw [Bool.eq_false_iff] at he
  apply he
  refine List.any_eq_true.mpr ⟨_,listed hw,List.any_eq_true.mpr ⟨_,listed hd,?_⟩⟩
  simp only [survives,show (3:ℤ)^5=243 by decide,show (3:ℤ)^4=81 by decide,
    Bool.and_eq_true]
  refine ⟨⟨⟨test3 hz (by omega),test4 h1 (by omega)⟩,test4 h2 (by omega)⟩,
    List.any_eq_true.mpr ⟨_,listed hv,?_⟩⟩
  simp only [show (3:ℤ)^4=81 by decide,Bool.and_eq_true]
  refine ⟨⟨test4 hl (by omega),test4 ha (by omega)⟩,
    List.any_eq_true.mpr ⟨r.toNat,List.mem_range.mpr (by omega),test4 hb (by omega)⟩⟩

end Erdos406Runs.Intervals.Long.Gap
