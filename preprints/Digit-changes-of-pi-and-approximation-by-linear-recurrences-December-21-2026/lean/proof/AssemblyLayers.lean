import MeanTrialIndex

namespace PiClose

open Set Submodule

/-- A triangular family spans the entire row space when it spans each diagonal layer. -/
theorem span_top_of_layer_projections {R I : Type} [Fintype R]
    (V : Submodule ℂ (R → ℂ)) (grade : R → ℕ) (D : ℕ → Type)
    (row : ∀ s, D s → R)
    (hrow : ∀ r, ∃ d : D (grade r), row (grade r) d = r)
    (S : ℕ → Finset I) (v : ℕ → I → R → ℂ)
    (hv : ∀ s i, i ∈ S s → v s i ∈ V)
    (hz : ∀ s i, i ∈ S s → ∀ r, grade r < s → v s i r = 0)
    (hspan : ∀ s, columnSpan (K := ℂ) (fun i d => v s i (row s d)) (S s) = ⊤) :
    V = ⊤ := by
  classical
  have step (s : ℕ) (q : D s → ℂ) :
      ∃ y ∈ V, (∀ r, grade r < s → y r = 0) ∧ (fun d => y (row s d)) = q := by
    have hq : q ∈ columnSpan (K := ℂ) (fun i d => v s i (row s d)) (S s) := by
      rw [hspan]
      exact mem_top
    unfold columnSpan at hq
    induction hq using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, hi, rfl⟩ := ha
      exact ⟨v s i, hv s i hi, hz s i hi, rfl⟩
    | zero => exact ⟨0, V.zero_mem, fun _ _ => rfl, rfl⟩
    | add x y _ _ ih jh =>
      obtain ⟨a, ha, ha', rfl⟩ := ih
      obtain ⟨b, hb, hb', rfl⟩ := jh
      exact ⟨a+b, V.add_mem ha hb, fun r hr => by simp [ha' r hr, hb' r hr], rfl⟩
    | smul c x _ ih =>
      obtain ⟨a, ha, ha', rfl⟩ := ih
      exact ⟨c • a, V.smul_mem c ha, fun r hr => by simp [ha' r hr], rfl⟩
  refine eq_top_iff.mpr (fun q _ => ?_)
  have agree (n : ℕ) : ∃ y ∈ V, ∀ r, grade r < n → y r = q r := by
    induction n with
    | zero => exact ⟨0, V.zero_mem, fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
    | succ s ih =>
      obtain ⟨x,hx,hq⟩ := ih
      obtain ⟨y,hy,hlo,hdiag⟩ := step s (fun d => q (row s d) - x (row s d))
      refine ⟨x+y, V.add_mem hx hy, fun r hr => ?_⟩
      rcases (Nat.le_of_lt_succ hr).lt_or_eq with h | h
      · simp [hq r h, hlo r h]
      subst s
      obtain ⟨d,hd⟩ := hrow r
      have he : y (row (grade r) d) = q (row (grade r) d) - x (row (grade r) d) := congrFun hdiag d
      rw [hd] at he
      rw [Pi.add_apply, he, add_sub_cancel]
  obtain ⟨y,hy,h⟩ := agree (Finset.univ.sup grade + 1)
  have he : y = q := funext fun r => h r (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ r)))
  exact he ▸ hy

end PiClose
