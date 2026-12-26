import MeanLaw

namespace PiClose

noncomputable section

open scoped BigOperators

def meanVecEquiv (n : ℕ) : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) where
  toFun q := Fin.cons q.1 q.2
  invFun z := (z 0, fun i => z i.succ)
  left_inv q := by ext <;> simp
  right_inv z := by funext i; exact Fin.cases (by simp) (fun _ => by simp) i

def MeanLaw.split {n : ℕ} (p : MeanLaw (Fin (n + 1) → ℕ)) :
    MeanLaw (ℕ × (Fin n → ℕ)) := p.pull (meanVecEquiv n)

def MeanLaw.head {n : ℕ} (p : MeanLaw (Fin (n + 1) → ℕ)) : MeanLaw ℕ :=
  p.split.marginal

def MeanLaw.tail {n : ℕ} (p : MeanLaw (Fin (n + 1) → ℕ)) (j : ℕ) :
    MeanLaw (Fin n → ℕ) := p.split.condition j

def meanVecTail {n : ℕ} (a : Fin (n + 1) → ℕ) : Fin n → ℕ := fun i => a i.succ

@[simp] theorem meanVecTail_cons {n : ℕ} (r : ℕ) (a : Fin n → ℕ) :
    meanVecTail (Fin.cons r a) = a := by funext i; simp [meanVecTail]

theorem meanVec_cons_tail {n : ℕ} (a : Fin (n + 1) → ℕ) :
    Fin.cons (a 0) (meanVecTail a) = a := (meanVecEquiv n).apply_symm_apply a

theorem MeanLaw.split_mass {n : ℕ} (p : MeanLaw (Fin (n + 1) → ℕ))
    (j : ℕ) (a : Fin n → ℕ) : p.split.mass (j, a) = p.mass (Fin.cons j a) := rfl

theorem MeanLaw.head_mass {n : ℕ} (p : MeanLaw (Fin (n + 1) → ℕ)) (j : ℕ) :
    p.head.mass j = ∑' a : Fin n → ℕ, p.mass (Fin.cons j a) := rfl

theorem MeanLaw.tail_mass {n : ℕ} (p : MeanLaw (Fin (n + 1) → ℕ)) (j : ℕ) (a : Fin n → ℕ) :
    (p.tail j).mass a = p.mass (Fin.cons j a) / p.head.mass j := rfl

theorem MeanLaw.mass_head_mul_tail {n : ℕ} (p : MeanLaw (Fin (n + 1) → ℕ))
    (a : Fin (n + 1) → ℕ) : p.mass a = p.head.mass (a 0) * (p.tail (a 0)).mass (meanVecTail a) := by
  have h := p.split.mass_factor (a 0) (meanVecTail a)
  rw [p.split_mass, meanVec_cons_tail] at h
  exact h

def meanShift {n : ℕ} (a : Fin n → ℕ) (i : Fin n) (r : ℕ) : Fin n → ℕ :=
  Function.update a i (r + a i)

@[simp] theorem meanShift_head {n : ℕ} (a : Fin n → ℕ) (j r : ℕ) :
    meanShift (Fin.cons j a) 0 r = Fin.cons (r + j) a := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [meanShift]

@[simp] theorem meanShift_tail {n : ℕ} (a : Fin n → ℕ) (j r : ℕ) (i : Fin n) :
    meanShift (Fin.cons j a) i.succ r = Fin.cons j (meanShift a i r) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [meanShift, Ne.symm (Fin.succ_ne_zero i)]
  · by_cases h : k = i
    · simp [h, meanShift]
    · simp [h, meanShift]

def MeanLaw.HasRatios {n : ℕ} (p : MeanLaw (Fin n → ℕ))
    (lo hi : Fin n → ℝ) (A : ℝ) : Prop :=
  ∀ a i r, (lo i) ^ r ≤ p.mass (meanShift a i r) / p.mass a ∧
    p.mass (meanShift a i r) / p.mass a ≤ A * (hi i) ^ r

theorem MeanLaw.tail_hasRatios {n : ℕ} {p : MeanLaw (Fin (n + 1) → ℕ)}
    {lo hi : Fin (n + 1) → ℝ} {A : ℝ} (h : p.HasRatios lo hi A) (j : ℕ) :
    (p.tail j).HasRatios (fun i => lo i.succ) (fun i => hi i.succ) A := by
  intro a i r
  have hr := h (Fin.cons j a) i.succ r
  rw [meanShift_tail] at hr
  simpa only [MeanLaw.tail_mass, div_div_div_cancel_right₀ (p.head.pos j).ne'] using hr

theorem MeanLaw.head_hasRatios {n : ℕ} {p : MeanLaw (Fin (n + 1) → ℕ)}
    {lo hi : Fin (n + 1) → ℝ} {A : ℝ} (h : p.HasRatios lo hi A) (j r : ℕ) :
    lo 0 ^ r ≤ p.head.mass (r + j) / p.head.mass j ∧
    p.head.mass (r + j) / p.head.mass j ≤ A * hi 0 ^ r := by
  have hs (j : ℕ) : Summable (fun a : Fin n → ℕ => p.mass (Fin.cons j a)) :=
    ((summable_prod_of_nonneg (fun q => (p.split.pos q).le)).mp p.split.summable).1 j
  constructor
  · apply (le_div_iff₀ (p.head.pos j)).mpr
    rw [MeanLaw.head_mass, MeanLaw.head_mass, ← tsum_mul_left]
    exact ((hs j).mul_left _).tsum_le_tsum (fun a =>
      (le_div_iff₀ (p.pos _)).mp (by simpa only [meanShift_head] using (h (Fin.cons j a) 0 r).1))
      (hs (r + j))
  · apply (div_le_iff₀ (p.head.pos j)).mpr
    rw [MeanLaw.head_mass, MeanLaw.head_mass, ← tsum_mul_left]
    exact (hs (r + j)).tsum_le_tsum (fun a => by
      exact
        (div_le_iff₀ (p.pos _)).mp (by simpa only [meanShift_head] using (h (Fin.cons j a) 0 r).2))
      ((hs j).mul_left _)

def meanCondHead : {n : ℕ} → MeanLaw (Fin n → ℕ) → (Fin n → ℕ) → Fin n → MeanLaw ℕ
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, p, a, i =>
      Fin.cases p.head (meanCondHead (p.tail (a 0)) (meanVecTail a)) i

def meanCondMass {n : ℕ} (p : MeanLaw (Fin n → ℕ)) (a : Fin n → ℕ) (i : Fin n) : ℝ :=
  (meanCondHead p a i).mass (a i)

def meanCondHazard {n : ℕ} (p : MeanLaw (Fin n → ℕ)) (a : Fin n → ℕ) (i : Fin n) : ℝ :=
  meanHazard (meanCondHead p a i).mass (a i)

def meanCondLogSurvival {n : ℕ} (p : MeanLaw (Fin n → ℕ)) (a : Fin n → ℕ) (i : Fin n) : ℝ :=
  meanSurvivalLog (meanCondHead p a i).mass (a i)

theorem meanCondHead_ratios {n : ℕ} {p : MeanLaw (Fin n → ℕ)} {lo hi : Fin n → ℝ} {A : ℝ}
    (h : p.HasRatios lo hi A) (a : Fin n → ℕ) (i : Fin n) (j r : ℕ) :
    lo i ^ r ≤ (meanCondHead p a i).mass (r + j) / (meanCondHead p a i).mass j ∧
    (meanCondHead p a i).mass (r + j) / (meanCondHead p a i).mass j ≤ A * hi i ^ r := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · exact p.head_hasRatios h j r
    · exact ih (p.tail_hasRatios h (a 0)) (meanVecTail a) k

theorem meanCondMass_factor {n : ℕ} (p : MeanLaw (Fin n → ℕ)) (a : Fin n → ℕ) :
    p.mass a = ∏ i, meanCondMass p a i := by
  induction n with
  | zero =>
    classical
    let : Unique (Fin 0 → ℕ) := uniqueOfSubsingleton a
    rw [Fin.prod_univ_zero]
    have ht := p.total
    rw [tsum_fintype, Fintype.sum_unique] at ht
    exact ht
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    change _ = p.head.mass (a 0) *
      ∏ i : Fin n, meanCondMass (p.tail (a 0)) (meanVecTail a) i
    rw [← ih]
    exact p.mass_head_mul_tail a

end

end PiClose



