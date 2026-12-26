import MeanCondition

namespace PiClose

noncomputable section

open scoped BigOperators

def MeanLaw.HasNatRatios (p : MeanLaw ℕ) (lo hi A : ℝ) : Prop :=
  ∀ j r, lo ^ r ≤ p.mass (r + j) / p.mass j ∧ p.mass (r + j) / p.mass j ≤ A * hi ^ r

def meanCondFun {n : ℕ} (p : MeanLaw (Fin n → ℕ)) (i : Fin n)
    (f : MeanLaw ℕ → ℕ → ℝ) (a : Fin n → ℕ) : ℝ :=
  f (meanCondHead p a i) (a i)

@[simp] theorem meanCondFun_cons_zero {n : ℕ} (p : MeanLaw (Fin (n + 1) → ℕ))
    (f : MeanLaw ℕ → ℕ → ℝ) (j : ℕ) (a : Fin n → ℕ) :
    meanCondFun p 0 f (Fin.cons j a) = f p.head j := by simp [meanCondFun, meanCondHead]

@[simp] theorem meanCondFun_cons_succ {n : ℕ} (p : MeanLaw (Fin (n + 1) → ℕ)) (i : Fin n)
    (f : MeanLaw ℕ → ℕ → ℝ) (j : ℕ) (a : Fin n → ℕ) :
    meanCondFun p i.succ f (Fin.cons j a) =
      meanCondFun (p.tail j) i f a := by simp [meanCondFun, meanCondHead]

theorem MeanLaw.integrable_split_iff {n : ℕ} (p : MeanLaw (Fin (n + 1) → ℕ))
    (f : (Fin (n + 1) → ℕ) → ℝ) :
    p.split.Integrable (fun q => f (Fin.cons q.1 q.2)) ↔ p.Integrable f :=
  (meanVecEquiv n).summable_iff (f := fun q => p.mass q * f q)

theorem MeanLaw.expect_split {n : ℕ} (p : MeanLaw (Fin (n + 1) → ℕ))
    (f : (Fin (n + 1) → ℕ) → ℝ) :
    p.split.expect (fun q => f (Fin.cons q.1 q.2)) = p.expect f :=
  (meanVecEquiv n).tsum_eq (fun q => p.mass q * f q)

theorem meanCondFun_nonneg {n : ℕ} {p : MeanLaw (Fin n → ℕ)}
    {lo hi : Fin n → ℝ} {A : ℝ} (h : p.HasRatios lo hi A) (i : Fin n)
    (f : MeanLaw ℕ → ℕ → ℝ)
    (hf : ∀ q : MeanLaw ℕ, q.HasNatRatios (lo i) (hi i) A → ∀ j, 0 ≤ f q j) (a : Fin n → ℕ) :
    0 ≤ meanCondFun p i f a :=
  hf (meanCondHead p a i) (meanCondHead_ratios h a i) (a i)

theorem meanCondFun_expect_bounds {n : ℕ} {p : MeanLaw (Fin n → ℕ)}
    {lo hi : Fin n → ℝ} {A : ℝ} (h : p.HasRatios lo hi A) (i : Fin n)
    (f : MeanLaw ℕ → ℕ → ℝ) {B C : ℝ}
    (hf : ∀ q : MeanLaw ℕ, q.HasNatRatios (lo i) (hi i) A →
      (∀ j, 0 ≤ f q j) ∧ q.Integrable (f q) ∧ B ≤ q.expect (f q) ∧ q.expect (f q) ≤ C) :
    p.Integrable (meanCondFun p i f) ∧ B ≤ p.expect (meanCondFun p i f) ∧
      p.expect (meanCondFun p i f) ≤ C := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert hf
    refine Fin.cases ?_ (fun i hf => ?_) i
    · intro hf
      obtain ⟨hn, hm, hlo, hhi⟩ := hf p.head (p.head_hasRatios h)
      have hI : p.split.Integrable (fun q => f p.head q.1) :=
        MeanLaw.integrable_marginal (p := p.split) hn hm
      have hE : p.split.expect (fun q => f p.head q.1) = p.head.expect (f p.head) :=
        MeanLaw.expect_marginal (p := p.split) hn hm
      have h₁ : p.Integrable (meanCondFun p 0 f) :=
        (p.integrable_split_iff _).mp (by simpa only [meanCondFun_cons_zero] using hI)
      have h₂ : p.expect (meanCondFun p 0 f) = p.head.expect (f p.head) := by
        rw [← p.expect_split]
        simpa only [meanCondFun_cons_zero] using hE
      exact ⟨h₁, h₂ ▸ hlo, h₂ ▸ hhi⟩
    · have hf' (j : ℕ) := ih (p.tail_hasRatios h j) i hf
      let G (j : ℕ) : ℝ := (p.tail j).expect (meanCondFun (p.tail j) i f)
      have hG (j : ℕ) : 0 ≤ G j := by
        exact tsum_nonneg (fun a => mul_nonneg ((p.tail j).pos a).le
          (meanCondFun_nonneg (p.tail_hasRatios h j) i f (fun q hq => (hf q hq).1) a))
      have hI : p.head.Integrable G := p.head.integrable_of_bound
        (fun j => by rw [abs_of_nonneg (hG j)]; exact (hf' j).2.2)
      have hIn : p.split.Integrable (fun q => meanCondFun (p.tail q.1) i f q.2) :=
        MeanLaw.integrable_prod_nonneg (p := p.split)
          (fun q => meanCondFun_nonneg (p.tail_hasRatios h q.1) i f
            (fun l hl => (hf l hl).1) q.2)
          (fun j => (hf' j).1) hI
      have h₁ : p.Integrable (meanCondFun p i.succ f) :=
        (p.integrable_split_iff _).mp (by simpa only [meanCondFun_cons_succ] using hIn)
      have h₂ : p.expect (meanCondFun p i.succ f) = p.head.expect G := by
        rw [← p.expect_split]
        simp only [meanCondFun_cons_succ]
        exact MeanLaw.expect_prod hIn
      rw [h₂]
      refine ⟨h₁, ?_, ?_⟩
      · rw [← p.head.expect_const B]
        exact MeanLaw.expect_mono (p.head.integrable_const B) hI (fun j => (hf' j).2.1)
      · rw [← p.head.expect_const C]
        exact MeanLaw.expect_mono hI (p.head.integrable_const C) (fun j => (hf' j).2.2)

/-- Identical conditional expectations give identical joint expectations of the two terms. -/
theorem meanCondFun_expect_congr {n : ℕ} {p : MeanLaw (Fin n → ℕ)}
    {lo hi : Fin n → ℝ} {A : ℝ} (h : p.HasRatios lo hi A) (i : Fin n)
    (f g : MeanLaw ℕ → ℕ → ℝ) {C : ℝ}
    (hf : ∀ q : MeanLaw ℕ, q.HasNatRatios (lo i) (hi i) A →
      (∀ j, 0 ≤ f q j) ∧ q.Integrable (f q) ∧ q.expect (f q) ≤ C)
    (hg : ∀ q : MeanLaw ℕ, q.HasNatRatios (lo i) (hi i) A →
      (∀ j, 0 ≤ g q j) ∧ q.Integrable (g q) ∧ q.expect (g q) ≤ C)
    (he : ∀ q : MeanLaw ℕ, q.HasNatRatios (lo i) (hi i) A → q.expect (f q) = q.expect (g q)) :
    p.expect (meanCondFun p i f) = p.expect (meanCondFun p i g) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert hf hg he
    refine Fin.cases ?_ (fun i hf hg he => ?_) i
    · intro hf hg he
      rw [← p.expect_split, ← p.expect_split]
      simp only [meanCondFun_cons_zero]
      have hh := p.head_hasRatios h
      have hf' := hf p.head hh
      have hg' := hg p.head hh
      rw [MeanLaw.expect_marginal (p := p.split) hf'.1 hf'.2.1,
        MeanLaw.expect_marginal (p := p.split) hg'.1 hg'.2.1]
      exact he p.head hh
    · have hf' : p.Integrable (meanCondFun p i.succ f) :=
        (meanCondFun_expect_bounds h i.succ f (B := 0) (C := C)
          (fun q hq => ⟨(hf q hq).1, (hf q hq).2.1,
            tsum_nonneg (fun j => mul_nonneg (q.pos j).le ((hf q hq).1 j)), (hf q hq).2.2⟩)).1
      have hg' : p.Integrable (meanCondFun p i.succ g) :=
        (meanCondFun_expect_bounds h i.succ g (B := 0) (C := C)
          (fun q hq => ⟨(hg q hq).1, (hg q hq).2.1,
            tsum_nonneg (fun j => mul_nonneg (q.pos j).le ((hg q hq).1 j)), (hg q hq).2.2⟩)).1
      have hIf : p.split.Integrable (fun q => meanCondFun (p.tail q.1) i f q.2) := by
        simpa only [meanCondFun_cons_succ] using (p.integrable_split_iff _).mpr hf'
      have hIg : p.split.Integrable (fun q => meanCondFun (p.tail q.1) i g q.2) := by
        simpa only [meanCondFun_cons_succ] using (p.integrable_split_iff _).mpr hg'
      rw [← p.expect_split, ← p.expect_split]
      simp only [meanCondFun_cons_succ]
      rw [MeanLaw.expect_prod hIf, MeanLaw.expect_prod hIg]
      apply congrArg p.head.expect
      funext j
      exact ih (p.tail_hasRatios h j) i hf hg he
end

end PiClose


