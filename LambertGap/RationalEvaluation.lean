module

public import LambertGap.RationalLocal

@[expose] public section

namespace LambertGap.RootLocal

open Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem eval_ne_zero_of_dvd {p : K} {A B : K[X]} (h : A ∣ B)
    (hB : B.eval p ≠ 0) : A.eval p ≠ 0 := by
  intro hA
  exact hB (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h hA)

/-- Rational functions whose reduced denominator does not vanish at the point. -/
def regularAt (p : K) : Subring (RatFunc K) where
  carrier := {f | f.denom.eval p ≠ 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {f g} hf hg := eval_ne_zero_of_dvd (RatFunc.denom_add_dvd f g)
    (by simpa using mul_ne_zero hf hg)
  mul_mem' {f g} hf hg := eval_ne_zero_of_dvd (RatFunc.denom_mul_dvd f g)
    (by simpa using mul_ne_zero hf hg)
  neg_mem' {f} hf := by
    change f.denom.eval p ≠ 0 at hf
    rw [show -f = RatFunc.C (-1) * f by simp]
    exact eval_ne_zero_of_dvd (RatFunc.denom_mul_dvd _ _)
      (by simpa only [Polynomial.eval_mul, RatFunc.denom_C, Polynomial.eval_one, one_mul] using hf)

/-- Evaluation is a ring homomorphism on rational functions regular at the point. -/
def evalRegularAt (p : K) : regularAt p →+* K where
  toFun f := RatFunc.eval (RingHom.id K) p f
  map_zero' := RatFunc.eval_zero _ _
  map_one' := RatFunc.eval_one _ _
  map_add' f g := RatFunc.eval_add (RingHom.id K) p (by simpa [regularAt] using f.property) (by simpa [regularAt] using g.property)
  map_mul' f g := RatFunc.eval_mul (RingHom.id K) p (by simpa [regularAt] using f.property) (by simpa [regularAt] using g.property)

theorem polynomial_mem_regularAt (p : K) (P : K[X]) :
    algebraMap K[X] (RatFunc K) P ∈ regularAt p := by
  change (RatFunc.denom _).eval p ≠ 0
  simp

theorem inv_mem_regularAt {p : K} {f : RatFunc K}
    (hv : RatFunc.eval (RingHom.id K) p f ≠ 0) : f⁻¹ ∈ regularAt p := by
  have hf : f ≠ 0 := by intro h; simp [h] at hv
  apply eval_ne_zero_of_dvd (RatFunc.denom_inv_dvd hf)
  intro hn
  apply hv
  simp [RatFunc.eval, hn]

theorem eval_inv_regular {p : K} {f : RatFunc K}
    (hf : f ∈ regularAt p) (hv : RatFunc.eval (RingHom.id K) p f ≠ 0) :
    RatFunc.eval (RingHom.id K) p f⁻¹ = (RatFunc.eval (RingHom.id K) p f)⁻¹ := by
  have hn : f ≠ 0 := by intro h; simp [h] at hv
  have h := RatFunc.eval_mul (f := RingHom.id K) (a := p)
    (x := f) (y := f⁻¹) (by simpa [regularAt] using hf)
    (by simpa [regularAt] using (inv_mem_regularAt hv : f⁻¹ ∈ regularAt p))
  rw [mul_inv_cancel₀ hn, RatFunc.eval_one] at h
  apply (mul_left_cancel₀ hv)
  rw [← h, mul_inv_cancel₀ hv]

private theorem eval_pow_regular {p : K} {f : RatFunc K}
    (hf : f ∈ regularAt p) (n : ℕ) :
    RatFunc.eval (RingHom.id K) p (f^n) = (RatFunc.eval (RingHom.id K) p f)^n :=
  (evalRegularAt p).map_pow ⟨f,hf⟩ n

private theorem eval_sum_regular {p : K} {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, f i ∈ regularAt p) :
    RatFunc.eval (RingHom.id K) p (∑ i ∈ s, f i) =
      ∑ i ∈ s, RatFunc.eval (RingHom.id K) p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, RatFunc.eval_add (RingHom.id K) p
      (by simpa [regularAt] using hf i (Finset.mem_insert_self _ _))
      (by simpa [regularAt] using (regularAt p).sum_mem (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private theorem X_mem_regularAt (p : K) : (RatFunc.X : RatFunc K) ∈ regularAt p := by
  change (RatFunc.denom _).eval p ≠ 0
  simp

private theorem C_mem_regularAt (p Y : K) : RatFunc.C Y ∈ regularAt p := by
  change (RatFunc.denom _).eval p ≠ 0
  simp

private theorem geom_denom_regular (p : K) (n : ℕ) :
    1 - (RatFunc.X : RatFunc K)^n ∈ regularAt p :=
  (regularAt p).sub_mem (regularAt p).one_mem ((regularAt p).pow_mem (X_mem_regularAt p) n)

private theorem eval_geom_denom (p : K) (n : ℕ) :
    RatFunc.eval (RingHom.id K) p (1 - RatFunc.X^n) = 1-p^n := by
  have h := (evalRegularAt p).map_sub
    (1 : regularAt p) (⟨RatFunc.X, X_mem_regularAt p⟩ ^ n)
  change RatFunc.eval (RingHom.id K) p (1 - RatFunc.X^n) = _ at h
  simpa [evalRegularAt, eval_pow_regular (X_mem_regularAt p)] using h

private def HasEval (p : K) (f : RatFunc K) (v : K) : Prop :=
  f ∈ regularAt p ∧ RatFunc.eval (RingHom.id K) p f = v

private theorem HasEval.add {p v w : K} {f g : RatFunc K}
    (hf : HasEval p f v) (hg : HasEval p g w) : HasEval p (f+g) (v+w) := by
  refine ⟨(regularAt p).add_mem hf.1 hg.1, ?_⟩
  rw [RatFunc.eval_add (RingHom.id K) p (by simpa [regularAt] using hf.1)
    (by simpa [regularAt] using hg.1), hf.2, hg.2]

private theorem HasEval.mul {p v w : K} {f g : RatFunc K}
    (hf : HasEval p f v) (hg : HasEval p g w) : HasEval p (f*g) (v*w) := by
  refine ⟨(regularAt p).mul_mem hf.1 hg.1, ?_⟩
  rw [RatFunc.eval_mul (RingHom.id K) p (by simpa [regularAt] using hf.1)
    (by simpa [regularAt] using hg.1), hf.2, hg.2]

private theorem HasEval.inv {p v : K} {f : RatFunc K}
    (hf : HasEval p f v) (hv : v ≠ 0) : HasEval p f⁻¹ v⁻¹ := by
  have hn : RatFunc.eval (RingHom.id K) p f ≠ 0 := hf.2 ▸ hv
  exact ⟨inv_mem_regularAt hn, (eval_inv_regular hf.1 hn).trans (congrArg Inv.inv hf.2)⟩

private theorem HasEval.div {p v w : K} {f g : RatFunc K}
    (hf : HasEval p f v) (hg : HasEval p g w) (hw : w ≠ 0) :
    HasEval p (f/g) (v/w) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hw)

private theorem HasEval.pow {p v : K} {f : RatFunc K}
    (hf : HasEval p f v) (n : ℕ) : HasEval p (f^n) (v^n) :=
  ⟨(regularAt p).pow_mem hf.1 n, (eval_pow_regular hf.1 n).trans (congrArg (fun x => x^n) hf.2)⟩

private theorem HasEval.sum {p : K} {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (v : ι → K) (h : ∀ i ∈ s, HasEval p (f i) (v i)) :
    HasEval p (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
  refine ⟨(regularAt p).sum_mem (fun i hi => (h i hi).1), ?_⟩
  rw [eval_sum_regular s f (fun i hi => (h i hi).1)]
  exact Finset.sum_congr rfl (fun i hi => (h i hi).2)

private theorem hasEval_X (p : K) : HasEval p RatFunc.X p :=
  ⟨X_mem_regularAt p, RatFunc.eval_X _ _⟩

private theorem hasEval_C (p Y : K) : HasEval p (RatFunc.C Y) Y :=
  ⟨C_mem_regularAt p Y, RatFunc.eval_C _ _⟩

private theorem hasEval_one (p : K) : HasEval p 1 1 :=
  ⟨(regularAt p).one_mem, RatFunc.eval_one _ _⟩

private theorem hasEval_zpow {p : K} (hp : p ≠ 0) (n : ℤ) :
    HasEval p (RatFunc.X^n) (p^n) := by
  cases n with
  | ofNat n => simpa using (hasEval_X p).pow n
  | negSucc n =>
    simpa only [zpow_negSucc] using ((hasEval_X p).pow (n+1)).inv (pow_ne_zero _ hp)

private theorem hasEval_core (p Y : K) (hgeom : ∀ k : ℕ, 0 < k → 1-p^k ≠ 0)
    (s t : ℕ) : HasEval p (coreEntry RatFunc.X (RatFunc.C Y) s t) (coreEntry p Y s t) := by
  have hg (k : ℕ) : HasEval p (1-RatFunc.X^k) (1-p^k) :=
    ⟨geom_denom_regular p k, eval_geom_denom p k⟩
  apply HasEval.add
  · apply HasEval.mul ((hasEval_X p).pow (s*t))
    apply HasEval.add (hasEval_C p Y)
    apply HasEval.sum
    intro l hl
    exact (hasEval_one p).div (hg (l+1)) (hgeom _ (Nat.succ_pos l))
  · apply HasEval.sum
    intro j hj
    exact ((hasEval_X p).pow (s*j)).div (hg (t-j))
      (hgeom _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hj)))

private theorem hasEval_bordered (p Y : K) (hp : p ≠ 0)
    (hgeom : ∀ k : ℕ, 0 < k → 1-p^k ≠ 0) (s t : ℤ) :
    HasEval p (borderedEntry RatFunc.X (RatFunc.C Y) s t) (borderedEntry p Y s t) := by
  by_cases hs : s < 0 <;> by_cases ht : t < 0
  · simp only [borderedEntry, hs, ht, ite_true]
    exact ⟨(regularAt p).zero_mem, RatFunc.eval_zero _ _⟩
  · simpa only [borderedEntry, hs, ht, ite_true, ite_false] using hasEval_zpow hp (s*t)
  · simpa only [borderedEntry, hs, ht, ite_true, ite_false] using hasEval_zpow hp (s*t)
  · simpa only [borderedEntry, hs, ht, ite_false] using hasEval_core p Y hgeom s.toNat t.toNat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reduced denominator of the bordered determinant is nonzero at an admissible base. -/
theorem denom_rationalDeterminant_eval_ne_zero (p Y : K) (hp : p ≠ 0)
    (hgeom : ∀ k : ℕ, 0 < k → 1-p^k ≠ 0) (rows cols : ι → ℤ) :
    (rationalDeterminant Y rows cols).denom.eval p ≠ 0 := by
  let M : Matrix ι ι (regularAt p) := fun i j =>
    ⟨borderedEntry RatFunc.X (RatFunc.C Y) (rows i) (cols j),
      (hasEval_bordered p Y hp hgeom (rows i) (cols j)).1⟩
  have h := M.det.property
  have heq : (M.det : RatFunc K) = rationalDeterminant Y rows cols := by
    exact (regularAt p).subtype.map_det M
  rw [heq] at h
  exact h

/-- At an admissible base, rational-function evaluation recovers the scalar determinant. -/
theorem eval_rationalDeterminant (p Y : K) (hp : p ≠ 0)
    (hgeom : ∀ k : ℕ, 0 < k → 1-p^k ≠ 0) (rows cols : ι → ℤ) :
    RatFunc.eval (RingHom.id K) p (rationalDeterminant Y rows cols) =
      (Matrix.of fun i j => borderedEntry p Y (rows i) (cols j)).det := by
  let M : Matrix ι ι (regularAt p) := fun i j =>
    ⟨borderedEntry RatFunc.X (RatFunc.C Y) (rows i) (cols j),
      (hasEval_bordered p Y hp hgeom (rows i) (cols j)).1⟩
  have heq : (M.det : RatFunc K) = rationalDeterminant Y rows cols := by
    exact (regularAt p).subtype.map_det M
  have h := (evalRegularAt p).map_det M
  change RatFunc.eval (RingHom.id K) p (M.det : RatFunc K) = _ at h
  rw [heq] at h
  refine h.trans (congrArg Matrix.det ?_)
  ext i j
  exact (hasEval_bordered p Y hp hgeom (rows i) (cols j)).2

/-- Multiplication by an explicitly regular polynomial fraction preserves regularity
and evaluates by the usual fraction rule. -/
theorem regular_eval_polynomial_fraction_mul (p : K) (P Q : K[X]) (f : RatFunc K)
    (hQ : Q.eval p ≠ 0) (hf : f.denom.eval p ≠ 0) :
    ((algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) * f).denom.eval p ≠ 0 ∧
    RatFunc.eval (RingHom.id K) p
      ((algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) * f) =
        (P.eval p / Q.eval p) * RatFunc.eval (RingHom.id K) p f := by
  have hP : HasEval p (algebraMap K[X] (RatFunc K) P) (P.eval p) :=
    ⟨polynomial_mem_regularAt p P, by simp⟩
  have hQ' : HasEval p (algebraMap K[X] (RatFunc K) Q) (Q.eval p) :=
    ⟨polynomial_mem_regularAt p Q, by simp⟩
  exact (hP.div hQ' hQ).mul ⟨hf, rfl⟩

/-- Integer powers preserve regularity when the evaluated value is nonzero. -/
theorem zpow_mem_regularAt_of_eval_ne_zero {p : K} {f : RatFunc K}
    (hf : f ∈ regularAt p) (hv : RatFunc.eval (RingHom.id K) p f ≠ 0) (n : ℤ) :
    f^n ∈ regularAt p := by
  cases n with
  | ofNat n => simpa using (regularAt p).pow_mem hf n
  | negSucc n =>
    simp only [zpow_negSucc]
    apply inv_mem_regularAt
    rw [eval_pow_regular hf]
    exact pow_ne_zero _ hv

/-- Evaluation of a regular integer power follows the ordinary power rule. -/
theorem eval_zpow_of_eval_ne_zero {p : K} {f : RatFunc K}
    (hf : f ∈ regularAt p) (hv : RatFunc.eval (RingHom.id K) p f ≠ 0) (n : ℤ) :
    RatFunc.eval (RingHom.id K) p (f^n) = (RatFunc.eval (RingHom.id K) p f)^n := by
  cases n with
  | ofNat n => simpa using eval_pow_regular hf n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [eval_inv_regular ((regularAt p).pow_mem hf (n+1))
      (by rw [eval_pow_regular hf]; exact pow_ne_zero _ hv), eval_pow_regular hf]

/-- Finite products of regular rational functions evaluate factor by factor. -/
theorem eval_prod_regular {p : K} {α : Type*} (s : Finset α) (f : α → RatFunc K)
    (hf : ∀ i ∈ s, f i ∈ regularAt p) :
    RatFunc.eval (RingHom.id K) p (∏ i ∈ s, f i) =
      ∏ i ∈ s, RatFunc.eval (RingHom.id K) p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, RatFunc.eval_mul (RingHom.id K) p
      (by simpa [regularAt] using hf i (Finset.mem_insert_self _ _))
      (by simpa [regularAt] using (regularAt p).prod_mem (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

end
end LambertGap.RootLocal
