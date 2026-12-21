module

public import Block

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureScout

namespace FibFrame

/-- The two consecutive rows with freely varying frame indices. -/
def indexFrame (a h t : ℕ) (u v : ℚ) : ℚ × ℚ :=
  (row a h t (test u v), row a h (t+1) (test u v))

def indexStepA (a h t : ℕ) : Block ℚ :=
  let L := a+2*h+t
  ⟨-e (a+h)*F (a+t+1)*F (L+2), F (a+L+2)*F (L+2),
    -e (a+h)*F (a+t+1)*F (a+L+3),
    F (a+L+3)*F (a+L+2)+e (L+h)*F (a+2*h+1)*F (a+1)⟩

def indexStepT (a h t : ℕ) : Block ℚ :=
  let L := a+2*h+t
  ⟨0, F (L+2), -e (a+h)*F (a+t+1), F (a+L+2)+e (a+h)*F (t+1)⟩

def indexStepFixedLA (a h t : ℕ) : Block ℚ :=
  let L := a+2*h+t
  ⟨-e (a+h)*F t, F (L+1), -e (a+h)*F (a+t+1), F (a+L+2)⟩

theorem indexFrame_stepA (a h t : ℕ) (u v : ℚ) :
    (indexStepA a h t).act (indexFrame a h t u v) =
      (F (a+1)*F (a+2*h+t+2)) • indexFrame (a+1) h t u v := by
  apply Prod.ext
  · simp only [indexStepA, indexFrame, Block.act, Prod.smul_fst, smul_eq_mul]
    linear_combination -(F (a+2*h+t+2)) * row_first a h t (test u v)
  · simp only [indexStepA, indexFrame, Block.act, Prod.smul_snd, smul_eq_mul]
    linear_combination -(F (a+(a+2*h+t)+3)) * row_first a h t (test u v) -
      F (a+1) * row_second a h t u v

theorem indexFrame_stepT (a h t : ℕ) (u v : ℚ) :
    (indexStepT a h t).act (indexFrame a h t u v) =
      F (a+2*h+t+2) • indexFrame a h (t+1) u v := by
  apply Prod.ext
  · simp [indexFrame, indexStepT, Block.act]
  · simp only [indexStepT, indexFrame, Block.act, Prod.smul_snd, smul_eq_mul]
    linear_combination -row_next a h t u v

theorem indexFrame_stepFixedLA (a h t : ℕ) (ht : 0 < t) (u v : ℚ) :
    (indexStepFixedLA a h t).act (indexFrame a h t u v) =
      F (a+1) • indexFrame (a+1) h (t-1) u v := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  apply Prod.ext
  · simp only [indexStepFixedLA, indexFrame, Block.act, Prod.smul_fst, smul_eq_mul,
      Nat.succ_sub_one]
    have ha := row_first a h t (test u v)
    have he := row_next a h t u v
    simp only [Nat.succ_eq_add_one, Nat.add_assoc] at *
    norm_num at *
    linear_combination he - ha
  · simp only [indexStepFixedLA, indexFrame, Block.act, Prod.smul_snd, smul_eq_mul,
      Nat.succ_sub_one]
    linear_combination -row_first a h t.succ (test u v)

def indexBackCoeff (a h t : ℕ) : ℚ :=
  e (a+h)*F (a+t+1)

def indexStepBackT (a h t : ℕ) : Block ℚ :=
  let L := a+2*h+t
  ⟨F (a+L+2)+e (a+h)*F (t+1), -F (L+2), indexBackCoeff a h t, 0⟩

theorem indexFrame_stepBackT (a h t : ℕ) (u v : ℚ) :
    (indexStepBackT a h t).act (indexFrame a h (t+1) u v) =
      indexBackCoeff a h t • indexFrame a h t u v := by
  apply Prod.ext
  · simp only [indexStepBackT, indexBackCoeff, indexFrame, Block.act, Prod.smul_fst, smul_eq_mul]
    rw [show t+1+1=t+2 by omega]
    linear_combination -row_next a h t u v
  · simp [indexStepBackT, indexBackCoeff, indexFrame, Block.act]

def indexBlockAdd (B C : Block ℚ) : Block ℚ :=
  ⟨B.a+C.a, B.b+C.b, B.c+C.c, B.d+C.d⟩

theorem indexBlockAdd_act (B C : Block ℚ) (z : ℚ × ℚ) :
    (indexBlockAdd B C).act z = B.act z + C.act z := by
  apply Prod.ext <;> simp [indexBlockAdd, Block.act] <;> ring

/-- Increase height while keeping L fixed, with only slope-seven
denominators when this move is evaluated along the sample frame. -/
def indexStepFixedLH (a h t : ℕ) : Block ℚ :=
  let B := indexBackCoeff a h t
  let C := indexBackCoeff a h (t+1)
  let d := e h * luc (a+2*h+1)
  let U := indexStepBackT a h t
  let V := indexStepBackT a h (t+1)
  indexBlockAdd (indexBlockAdd (Block.eye.scale (B*C)) (V.scale (d*B)))
    ((U.mul V).scale (-1))

theorem indexFrame_stepFixedLH (a h t : ℕ) (ha : 2 ∣ a) (u v : ℚ) :
    (indexStepFixedLH a h t).act (indexFrame a h (t+2) u v) =
      (indexBackCoeff a h t * indexBackCoeff a h (t+1)) •
        indexFrame a (h+1) t u v := by
  have ht : t+2=t+1+1 := rfl
  rw [indexStepFixedLH, indexBlockAdd_act, indexBlockAdd_act, Block.act_scale,
    Block.act_scale, Block.act_scale, Block.act_eye, Block.act_mul, ht,
    indexFrame_stepBackT a h (t+1) u v, Block.act_smul, indexFrame_stepBackT]
  have h₀ := row_height a h t ha (test u v)
  have h₁ := row_height a h (t+1) ha (test u v)
  apply Prod.ext
  · simp only [indexFrame, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [← ht, h₀]
    ring
  · simp only [indexFrame, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [h₁, show t+1+1+1=t+1+2 by omega]
    ring

end FibFrame
