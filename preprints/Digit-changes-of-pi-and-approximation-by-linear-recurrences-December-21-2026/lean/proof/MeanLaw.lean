import MeanEntropy

namespace PiClose

noncomputable section

open scoped BigOperators

/-- A normalized strictly positive mass function on a discrete sample space. -/
structure MeanLaw (A : Type*) where
  mass : A → ℝ
  pos : ∀ a, 0 < mass a
  summable : Summable mass
  total : (∑' a, mass a) = 1

def MeanLaw.expect {A : Type*} (p : MeanLaw A) (f : A → ℝ) : ℝ :=
  ∑' a, p.mass a * f a

abbrev MeanLaw.Integrable {A : Type*} (p : MeanLaw A) (f : A → ℝ) : Prop :=
  Summable (fun a => p.mass a * f a)

theorem MeanLaw.mass_le_one {A : Type*} (p : MeanLaw A) (a : A) : p.mass a ≤ 1 := by
  rw [← p.total]
  exact p.summable.le_tsum a (fun b _ => (p.pos b).le)

theorem MeanLaw.expect_const {A : Type*} (p : MeanLaw A) (c : ℝ) :
    p.expect (fun _ => c) = c := by
  rw [MeanLaw.expect, tsum_mul_right, p.total, one_mul]

theorem MeanLaw.integrable_of_bound {A : Type*} (p : MeanLaw A)
    {f : A → ℝ} {C : ℝ} (h : ∀ a, |f a| ≤ C) : p.Integrable f := by
  apply Summable.of_abs
  apply (p.summable.mul_right C).of_nonneg_of_le (fun _ => abs_nonneg _)
  intro a
  rw [abs_mul, abs_of_pos (p.pos a)]
  exact mul_le_mul_of_nonneg_left (h a) (p.pos a).le

theorem MeanLaw.integrable_const {A : Type*} (p : MeanLaw A) (c : ℝ) :
    p.Integrable (fun _ => c) := p.summable.mul_right c

theorem MeanLaw.integrable_add {A : Type*} {p : MeanLaw A} {f g : A → ℝ}
    (hf : p.Integrable f) (hg : p.Integrable g) :
    p.Integrable (fun a => f a + g a) := by
  simpa only [MeanLaw.Integrable, mul_add] using hf.add hg

theorem MeanLaw.expect_add {A : Type*} {p : MeanLaw A} {f g : A → ℝ}
    (hf : p.Integrable f) (hg : p.Integrable g) :
    p.expect (fun a => f a + g a) = p.expect f + p.expect g := by
  simp only [MeanLaw.expect, mul_add, hf.tsum_add hg]

theorem MeanLaw.integrable_sub {A : Type*} {p : MeanLaw A} {f g : A → ℝ}
    (hf : p.Integrable f) (hg : p.Integrable g) :
    p.Integrable (fun a => f a - g a) := by
  simpa only [MeanLaw.Integrable, mul_sub] using hf.sub hg

theorem MeanLaw.expect_sub {A : Type*} {p : MeanLaw A} {f g : A → ℝ}
    (hf : p.Integrable f) (hg : p.Integrable g) :
    p.expect (fun a => f a - g a) = p.expect f - p.expect g := by
  simp only [MeanLaw.expect, mul_sub, hf.tsum_sub hg]

theorem MeanLaw.expect_mul_left {A : Type*} (p : MeanLaw A) (c : ℝ) (f : A → ℝ) :
    p.expect (fun a => c * f a) = c * p.expect f := by
  simp_rw [MeanLaw.expect, mul_left_comm _ c, tsum_mul_left]

theorem MeanLaw.expect_mono {A : Type*} {p : MeanLaw A} {f g : A → ℝ}
    (hf : p.Integrable f) (hg : p.Integrable g) (h : ∀ a, f a ≤ g a) :
    p.expect f ≤ p.expect g :=
  hf.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (h a) (p.pos a).le) hg

def MeanLaw.pull {A B : Type*} (p : MeanLaw B) (e : A ≃ B) : MeanLaw A where
  mass := p.mass ∘ e
  pos a := p.pos (e a)
  summable := e.summable_iff.mpr p.summable
  total := (e.tsum_eq p.mass).trans p.total

def MeanLaw.marginal {A B : Type*} [Nonempty B] (p : MeanLaw (A × B)) : MeanLaw A where
  mass a := ∑' b, p.mass (a, b)
  pos a := (p.pos (a, Classical.choice ‹Nonempty B›)).trans_le
    (((summable_prod_of_nonneg (fun q => (p.pos q).le)).mp p.summable).1 a |>.le_tsum _
      (fun b _ => (p.pos (a, b)).le))
  summable := ((summable_prod_of_nonneg (fun q => (p.pos q).le)).mp p.summable).2
  total := p.summable.tsum_prod.symm.trans p.total

def MeanLaw.condition {A B : Type*} [Nonempty B] (p : MeanLaw (A × B)) (a : A) :
    MeanLaw B where
  mass b := p.mass (a, b) / p.marginal.mass a
  pos b := div_pos (p.pos (a, b)) (p.marginal.pos a)
  summable := (((summable_prod_of_nonneg (fun q => (p.pos q).le)).mp p.summable).1 a).div_const _
  total := by
    rw [tsum_div_const]
    exact div_self (p.marginal.pos a).ne'

theorem MeanLaw.mass_factor {A B : Type*} [Nonempty B]
    (p : MeanLaw (A × B)) (a : A) (b : B) :
    p.mass (a, b) = p.marginal.mass a * (p.condition a).mass b := by
  simp only [MeanLaw.condition]
  field_simp [(p.marginal.pos a).ne']

theorem MeanLaw.expect_prod {A B : Type*} [Nonempty B]
    {p : MeanLaw (A × B)} {f : A × B → ℝ} (hf : p.Integrable f) :
    p.expect f = p.marginal.expect (fun a => (p.condition a).expect (fun b => f (a, b))) := by
  simp only [MeanLaw.expect]
  rw [hf.tsum_prod]
  apply tsum_congr
  intro a
  rw [← tsum_mul_left]
  exact tsum_congr (fun b => by rw [← mul_assoc, ← p.mass_factor])

theorem MeanLaw.integrable_prod_nonneg {A B : Type*} [Nonempty B]
    {p : MeanLaw (A × B)} {f : A × B → ℝ} (hf : ∀ q, 0 ≤ f q)
    (hb : ∀ a, (p.condition a).Integrable (fun b => f (a, b)))
    (ha : p.marginal.Integrable (fun a => (p.condition a).expect (fun b => f (a, b)))) :
    p.Integrable f := by
  apply (summable_prod_of_nonneg (fun q => mul_nonneg (p.pos q).le (hf q))).mpr
  constructor
  · intro a
    exact ((hb a).mul_left (p.marginal.mass a)).congr
      (fun b => by rw [← mul_assoc, ← p.mass_factor])
  · refine ha.congr (fun a => ?_)
    change p.marginal.mass a * (∑' b, (p.condition a).mass b * f (a, b)) =
      ∑' b, p.mass (a, b) * f (a, b)
    rw [← tsum_mul_left]
    exact tsum_congr (fun b => by rw [← mul_assoc, ← p.mass_factor])

theorem MeanLaw.integrable_marginal {A B : Type*} [Nonempty B]
    {p : MeanLaw (A × B)} {f : A → ℝ} (hf : ∀ a, 0 ≤ f a)
    (h : p.marginal.Integrable f) : p.Integrable (fun q => f q.1) := by
  have hc : ∀ a, (p.condition a).Integrable (fun _ => f a) :=
    fun a => (p.condition a).integrable_const (f a)
  have hm : p.marginal.Integrable (fun a => (p.condition a).expect (fun _ => f a)) := by
    simpa only [MeanLaw.expect_const] using h
  exact MeanLaw.integrable_prod_nonneg (p := p) (f := fun q : A × B => f q.1) (fun q => hf q.1) hc hm

theorem MeanLaw.expect_marginal {A B : Type*} [Nonempty B]
    {p : MeanLaw (A × B)} {f : A → ℝ} (hf : ∀ a, 0 ≤ f a)
    (h : p.marginal.Integrable f) : p.expect (fun q => f q.1) = p.marginal.expect f := by
  rw [MeanLaw.expect_prod (MeanLaw.integrable_marginal hf h)]
  simp only [MeanLaw.expect_const]

theorem MeanLaw.integrable_pull_iff {A B : Type*} (p : MeanLaw B) (e : A ≃ B) (f : B → ℝ) :
    (p.pull e).Integrable (f ∘ e) ↔ p.Integrable f :=
  e.summable_iff (f := fun b => p.mass b * f b)

theorem MeanLaw.expect_pull {A B : Type*} (p : MeanLaw B) (e : A ≃ B) (f : B → ℝ) :
    (p.pull e).expect (f ∘ e) = p.expect f :=
  e.tsum_eq (fun b => p.mass b * f b)
end

end PiClose




