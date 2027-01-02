module

public import Universal

@[expose] public section

/-! The restarted comparison with the first increment prescribed modulo the cut width. -/
set_option autoImplicit false
namespace Erdos406Runs.Intervals.Long
open Erdos406Runs.Witness Erdos406Runs.Restart
open Erdos406Runs.FirstZeroLow Erdos406Runs.FirstZeroPowers

def WorksAt (J n : ℕ) (c y : ℤ) : Prop :=
  ∃ w : ℤ, ∀ j ≤ J, CleanTo n (Pattern w y c j)

def OccursAt (J n : ℕ) (c y : ℤ) : Prop :=
  ∃ (a p : ℕ) (x : ℤ) (e : ℕ), 1 ≤ a ∧ p+n ≤ a ∧ AtPower a e x ∧
    Cut x.toNat (2*J) p n c ∧ (∀ j ≤ J, CleanTo (height a+p+n) (actual a e j)) ∧
    actual a e 1 / 3^(height a+p) - actual a e 0 / 3^(height a+p) ≡ y [ZMOD (3 : ℤ)^n]

private lemma cut_mono {x K J p n : ℕ} {c : ℤ} (hK : K ≤ J)
    (h : Cut x J p n c) : Cut x K p n c := by
  obtain ⟨S,q,eq,lo,hi⟩ := h
  have hs : (3 : ℤ)^K ≤ 3^J := pow_le_pow_right₀ (by decide) hK
  have hp (n : ℕ) : 0 ≤ (3 : ℤ)^n := (pos3i n).le
  refine ⟨S,q,eq,?_,?_⟩
  · by_cases hS : S < 0
    · exact lo.trans (mul_le_mul_of_nonpos_right hs hS.le)
    · exact (neg_nonpos.mpr (hp p)).trans (mul_nonneg (hp K) (le_of_not_gt hS))
  · by_cases hS : S < 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (hp K) hS.le).trans (hp p)
    · exact (mul_le_mul_of_nonneg_right hs (le_of_not_gt hS)).trans hi

theorem occursAt_mono {J' J n : ℕ} {c y : ℤ} (hJ : J' ≤ J)
    (h : OccursAt J n c y) : OccursAt J' n c y := by
  obtain ⟨a,p,x,e,ha,room,hp,cut,clean,hy⟩ := h
  exact ⟨a,p,x,e,ha,room,hp,cut_mono (by omega) cut,
    fun j hj => clean j (hj.trans hJ),hy⟩

/-- Adapted from `Restart.fromQuotients`. Keeping the selected rows themselves
retains the first increment `quo U p 0`. -/
private lemma selected_pattern {U : Rows} {J p n : ℕ} {c : ℤ}
    (hJ : J ≤ n)
    (form : ∀ i < J, ∃ z : ℤ, quo U p i = quo U p 0 + aa i*c + 3^(n-i)*z)
    (j : ℕ) (hj : j ≤ J) :
    (selectRows U p j : ℤ) ≡ Pattern (selectRows U p 0) (quo U p 0) c j [ZMOD (3 : ℤ)^n] := by
  induction j with
  | zero => simp [Pattern, aa, A, cc, curve]
  | succ j ih =>
    obtain ⟨z,hz⟩ := form j (by omega)
    have hq : quo U p j ≡ quo U p 0 + aa j*c [ZMOD (3 : ℤ)^(n-j)] := by
      rw [hz]
      exact Int.add_mul_emod_self_left ..
    have hstep := hq.mul_left' (c := (3 : ℤ)^j)
    rw [← pow_add, Nat.add_sub_of_le (show j ≤ n by omega), ← selectedDiff] at hstep
    have h := (ih (by omega)).add hstep
    have ht : Pattern (selectRows U p 0) (quo U p 0) c (j+1) =
        Pattern (selectRows U p 0) (quo U p 0) c j + (3 : ℤ)^j*(quo U p 0+aa j*c) := by
      simp only [Pattern, nextA, nextC]
      ring
    simpa only [delta, ← add_sub_assoc, add_sub_cancel_left, ← ht] using h

theorem worksAt_of_occursAt {J n : ℕ} {c y : ℤ}
    (hJ : 3 ≤ J) (hn : J ≤ n) (h : OccursAt J n c y) : WorksAt J n c y := by
  obtain ⟨a,p,x,e,ha,room,hp,cut,clean,hy⟩ := h
  obtain ⟨U,hx,eq⟩ := rowsOfPower ha hp
  have cl (j : ℕ) (hj : j ≤ J) : Clean (height a+p+n) (normalized a U j) := by
    have h := clean j hj
    rw [eq] at h
    exact clean_nat h
  have form := powerQuotients ha hx room (cut_mono (by omega : J ≤ 2*J) cut) hJ hn cl
  let V := selectRows (normalized a U) (height a+p)
  let y₀ := quo (normalized a U) (height a+p) 0
  have hq : y₀ ≡ y [ZMOD (3 : ℤ)^n] := by
    rw [eq, eq] at hy
    simpa only [y₀, quo, Nat.add_zero, Nat.zero_add, Int.natCast_ediv, Int.natCast_pow,
      show ((3 : ℕ) : ℤ) = 3 by rfl] using hy
  refine ⟨V 0, fun j hj => ?_⟩
  have hclean : CleanTo n (V j) := clean_int (selectedClean hn cl j hj)
  have step : (V j : ℤ) ≡ Pattern (V 0) y₀ c j [ZMOD (3 : ℤ)^n] :=
    selected_pattern hn form j hj
  have repl : Pattern (V 0) y₀ c j ≡ Pattern (V 0) y c j [ZMOD (3 : ℤ)^n] :=
    ((hq.mul_left (aa j)).add_left (V 0)).add_right (cc j*c)
  unfold CleanTo at *
  rw [← step.trans repl]
  exact hclean

theorem occursAt_of_worksAt {J n : ℕ} {c y : ℤ}
    (hJ : 1 ≤ J) (hn : 0 < n) (h : WorksAt J n c y) : OccursAt J n c y := by
  obtain ⟨w,clean⟩ := h
  obtain ⟨a,p,_,make⟩ := universal hn J
  obtain ⟨x,interior,realizes⟩ := make c
  obtain ⟨e,_,hp,_,win⟩ := realizes w y 0 0
  refine ⟨a,p,x,e,by have := interior.1.1; omega,interior.2.1,hp,interior.2.2,
    fun j hj => (win j hj).clean (clean j hj),?_⟩
  have first := (win 1 hJ).2.sub (win 0 (Nat.zero_le J)).2
  simpa only [Pattern, show aa 0 = 0 by rfl, show aa 1 = 1 by rfl,
    show cc 0 = 0 by rfl, show cc 1 = 0 by rfl, zero_mul, one_mul,
    add_zero, add_sub_cancel_left] using first

theorem occursAt_iff_worksAt {J n : ℕ} {c y : ℤ}
    (hJ : 3 ≤ J) (hn : J ≤ n) : OccursAt J n c y ↔ WorksAt J n c y :=
  ⟨worksAt_of_occursAt hJ hn, occursAt_of_worksAt (by omega) (by omega)⟩

#print axioms occursAt_mono
#print axioms worksAt_of_occursAt
#print axioms occursAt_of_worksAt
#print axioms occursAt_iff_worksAt

end Erdos406Runs.Intervals.Long
