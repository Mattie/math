module

public import LambertGap.CollisionIntegralFormula
public import LambertGap.UnequalProfiles

@[expose] public section

/-! Rational affine bounds for the unequal pole profile on closed panels. -/
namespace LambertGap.UnequalCutoff

open Set Cutoff

structure Affine where
  slope : ℚ
  intercept : ℚ

namespace Affine

def rat (f : Affine) (t : ℚ) : ℚ := f.slope*t + f.intercept

noncomputable def real (f : Affine) (t : ℝ) : ℝ :=
  (f.slope : ℝ)*t + (f.intercept : ℝ)

def const (v : ℚ) : Affine := ⟨0, v⟩

def variableLine : Affine := ⟨1, 0⟩

instance : Add Affine := ⟨fun f g => ⟨f.slope+g.slope, f.intercept+g.intercept⟩⟩
instance : Sub Affine := ⟨fun f g => ⟨f.slope-g.slope, f.intercept-g.intercept⟩⟩
instance : SMul ℚ Affine := ⟨fun c f => ⟨c*f.slope, c*f.intercept⟩⟩

@[simp] theorem real_const (v : ℚ) (t : ℝ) : (const v).real t = (v : ℝ) := by
  simp [const, real]

@[simp] theorem real_variableLine (t : ℝ) : variableLine.real t = t := by
  simp [variableLine, real]

@[simp] theorem real_add (f g : Affine) (t : ℝ) : (f+g).real t = f.real t+g.real t := by
  change (((f.slope+g.slope : ℚ) : ℝ)*t + ((f.intercept+g.intercept : ℚ) : ℝ)) = _
  push_cast [real]
  ring

@[simp] theorem real_sub (f g : Affine) (t : ℝ) : (f-g).real t = f.real t-g.real t := by
  change (((f.slope-g.slope : ℚ) : ℝ)*t + ((f.intercept-g.intercept : ℚ) : ℝ)) = _
  push_cast [real]
  ring

@[simp] theorem real_smul (c : ℚ) (f : Affine) (t : ℝ) : (c • f).real t = (c : ℝ)*f.real t := by
  change (((c*f.slope : ℚ) : ℝ)*t + ((c*f.intercept : ℚ) : ℝ)) = _
  push_cast [real]
  ring

theorem cast_rat (f : Affine) (t : ℚ) : (f.rat t : ℝ) = f.real (t : ℝ) := by
  simp only [rat, real, Rat.cast_add, Rat.cast_mul]

/-- Compare affine functions at both endpoints. -/
def below (l r : ℚ) (f g : Affine) : Bool :=
  decide (f.rat l ≤ g.rat l) && decide (f.rat r ≤ g.rat r)

theorem le_on_panel {l r : ℚ} {f g : Affine} (h : below l r f g = true)
    {t : ℝ} (ht : t ∈ Icc (l : ℝ) (r : ℝ)) : f.real t ≤ g.real t := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
  have hl : f.real (l : ℝ) ≤ g.real (l : ℝ) := by
    rw [← cast_rat, ← cast_rat]
    exact_mod_cast h.1
  have hr : f.real (r : ℝ) ≤ g.real (r : ℝ) := by
    rw [← cast_rat, ← cast_rat]
    exact_mod_cast h.2
  unfold real at *
  rcases le_total (f.slope : ℝ) g.slope with hs | hs
  · nlinarith only [hl, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.1)]
  · nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht.2)]

def minOn (l r : ℚ) (f g : Affine) : Option Affine :=
  if below l r f g then some f else if below l r g f then some g else none

def maxOn (l r : ℚ) (f g : Affine) : Option Affine :=
  if below l r f g then some g else if below l r g f then some f else none

theorem real_minOn {l r : ℚ} {f g line : Affine} (h : minOn l r f g = some line)
    {t : ℝ} (ht : t ∈ Icc (l : ℝ) (r : ℝ)) :
    line.real t = min (f.real t) (g.real t) := by
  unfold minOn at h
  split at h
  · cases h
    exact (min_eq_left (le_on_panel ‹_› ht)).symm
  · split at h
    · cases h
      exact (min_eq_right (le_on_panel ‹_› ht)).symm
    · cases h

theorem real_maxOn {l r : ℚ} {f g line : Affine} (h : maxOn l r f g = some line)
    {t : ℝ} (ht : t ∈ Icc (l : ℝ) (r : ℝ)) :
    line.real t = max (f.real t) (g.real t) := by
  unfold maxOn at h
  split at h
  · cases h
    exact (max_eq_right (le_on_panel ‹_› ht)).symm
  · split at h
    · cases h
      exact (max_eq_left (le_on_panel ‹_› ht)).symm
    · cases h

end Affine

open LambertGap.UnequalCutoff.Affine

def residue (l r x : ℚ) : ℤ × Affine :=
  let k := ⌊x/((l+r)/2)⌋
  (k, ⟨-(k : ℚ), x⟩)

private theorem real_residue (l r x : ℚ) (t : ℝ) :
    (residue l r x).2.real t = (x : ℝ) - ((residue l r x).1 : ℝ)*t := by
  simp [residue, real]
  ring

def fits (l r : ℚ) (f : Affine) : Bool :=
  below l r (const 0) f && below l r f variableLine

private theorem real_fits {l r : ℚ} {f : Affine} (h : fits l r f = true)
    {t : ℝ} (ht : t ∈ Icc (l : ℝ) (r : ℝ)) :
    0 ≤ f.real t ∧ f.real t ≤ t := by
  simp only [fits, Bool.and_eq_true] at h
  simpa only [real_const, real_variableLine, Rat.cast_zero] using
    And.intro (le_on_panel h.1 ht) (le_on_panel h.2 ht)

def collisionLine (l r a b c : ℚ) : Option Affine :=
  let (i,u) := residue l r a
  let (j,v) := residue l r b
  let (k,w) := residue l r c
  if fits l r u && fits l r v && fits l r w then do
    let uv ← minOn l r u v
    let uw ← minOn l r u w
    let vw ← minOn l r v w
    let uvw ← minOn l r uv w
    let m := i+k-j
    let B := fun j => (collisionCost j : ℚ)
    pure (B m • variableLine +
      (B (m+1) - B m) • u + (B (m-1)-B m) • v + (B (m+1)-B m) • w +
      (2*B m - B (m+1) - B (m-1)) • uv +
      (B (m+2) - 2*B (m+1) + B m) • uw +
      (2*B m - B (m+1) - B (m-1)) • vw +
      (3*B (m+1) + B (m-1) - B (m+2) - 3*B m) • uvw)
  else none

private theorem real_collisionLine {l r a b c : ℚ} {line : Affine}
    (h : collisionLine l r a b c = some line) {t : ℝ}
    (hpos : 0 < t) (ht : t ∈ Icc (l : ℝ) (r : ℝ)) :
    line.real t =
      ∫ z in (0 : ℝ)..t, (collisionCost
        (intervalCount 0 (a : ℝ) t z + intervalCount (b : ℝ) (c : ℝ) t z) : ℝ) := by
  unfold collisionLine at h
  dsimp only at h
  split at h
  · rename_i hfits
    rw [Bool.and_eq_true, Bool.and_eq_true] at hfits
    obtain ⟨⟨hu,hv⟩,hw⟩ := hfits
    have hru := real_fits hu ht
    have hrv := real_fits hv ht
    have hrw := real_fits hw ht
    rw [real_residue] at hru hrv hrw
    rw [collisionIntegral_of_endpoint_bounds hpos hru hrv hrw]
    cases huv : minOn l r (residue l r a).2 (residue l r b).2 with
    | none => simp [huv] at h
    | some uv =>
      cases huw : minOn l r (residue l r a).2 (residue l r c).2 with
      | none => simp [huv, huw] at h
      | some uw =>
        cases hvw : minOn l r (residue l r b).2 (residue l r c).2 with
        | none => simp [huv, huw, hvw] at h
        | some vw =>
          cases huvw : minOn l r uv (residue l r c).2 with
          | none => simp [huv, huw, hvw, huvw] at h
          | some uvw =>
            simp [huv, huw, hvw, huvw] at h
            rw [← h]
            simp only [real_add, real_smul, real_variableLine, real_minOn huvw ht, real_minOn huv ht,
              real_minOn huw ht, real_minOn hvw ht, real_residue]
            push_cast
            ring
  · cases h

def highLine (l r : ℚ) : Option Affine := do
  let u ← maxOn l r (const (171/160) - variableLine) (const 0)
  let v ← maxOn l r (const (174/160) - variableLine) (const 0)
  let f ← minOn l r (const (168/160)) u
  let g ← minOn l r (const (169/160)) v
  pure (f+g)

private theorem real_highLine {l r : ℚ} {line : Affine} (h : highLine l r = some line)
    {t : ℝ} (ht : t ∈ Icc (l : ℝ) (r : ℝ)) : line.real t = unequalHighProfile t := by
  unfold highLine at h
  cases hu : maxOn l r (const (171/160) - variableLine) (const 0) with
  | none => simp [hu] at h
  | some u =>
    cases hv : maxOn l r (const (174/160) - variableLine) (const 0) with
    | none => simp [hu, hv] at h
    | some v =>
      cases hf : minOn l r (const (168/160)) u with
      | none => simp [hu, hv, hf] at h
      | some f =>
        cases hg : minOn l r (const (169/160)) v with
        | none => simp [hu, hv, hg] at h
        | some g =>
          simp [hu, hv, hf, hg] at h
          rw [← h]
          norm_num [unequalHighProfile, real_minOn hf ht, real_minOn hg ht,
            real_maxOn hu ht, real_maxOn hv ht]

inductive PoleBranch
  | high | row | col

/-- Evaluate one chosen upper branch, checking its affine formula throughout the panel. -/
def PoleBranch.line (branch : PoleBranch) (l r : ℚ) : Option Affine :=
  match branch with
  | .high => highLine l r
  | .row => (collisionLine l r (9/160) (12/160) (180/160)).map (const 1 - ·)
  | .col => (collisionLine l r (8/160) (13/160) (182/160)).map (const 1 - ·)

theorem PoleBranch.le_line {branch : PoleBranch} {l r : ℚ} {line : Affine}
    (h : branch.line l r = some line) {t : ℝ}
    (hpos : 0 < t) (ht : t ∈ Icc (l : ℝ) (r : ℝ)) :
    unequalPoleProfile t ≤ line.real t := by
  cases branch with
  | high =>
    rw [real_highLine h ht]
    exact min_le_left _ _
  | row =>
    obtain ⟨f, hf, he⟩ := Option.map_eq_some_iff.mp h
    rw [← he, real_sub, real_const, Rat.cast_one, real_collisionLine hf hpos ht]
    have hR : (∫ z in (0 : ℝ)..t, (collisionCost
        (intervalCount 0 ((9/160 : ℚ) : ℝ) t z +
          intervalCount ((12/160 : ℚ) : ℝ) ((180/160 : ℚ) : ℝ) t z) : ℝ)) =
        unequalRowCollision t := by norm_num [unequalRowCollision]
    rw [hR]
    exact (min_le_right _ _).trans (min_le_left _ _)
  | col =>
    obtain ⟨f, hf, he⟩ := Option.map_eq_some_iff.mp h
    rw [← he, real_sub, real_const, Rat.cast_one, real_collisionLine hf hpos ht]
    have hC : (∫ z in (0 : ℝ)..t, (collisionCost
        (intervalCount 0 ((8/160 : ℚ) : ℝ) t z +
          intervalCount ((13/160 : ℚ) : ℝ) ((182/160 : ℚ) : ℝ) t z) : ℝ)) =
        unequalColCollision t := by norm_num [unequalColCollision]
    rw [hC]
    exact (min_le_right _ _).trans (min_le_right _ _)

end LambertGap.UnequalCutoff
