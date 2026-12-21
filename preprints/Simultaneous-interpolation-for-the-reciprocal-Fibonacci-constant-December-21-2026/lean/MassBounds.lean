module

public import MassCore
public import Mathlib.Data.Rat.Floor

@[expose] public section

namespace FibonacciMass
open FibonacciSpacing.Numeric

def exactMass (rows : List Row) : ℚ :=
  (rows.map fun r => r.base + r.bonus).sum

theorem Row.credit_le (r : Row) : (r.credit : ℚ) / scale ≤ r.base + r.bonus := by
  apply (div_le_iff₀ (by norm_num [scale])).2
  push_cast [Row.credit]
  change (⌊scale*r.base⌋ : ℚ) + (⌊scale*r.bonus⌋ : ℚ) ≤ _
  linarith [Int.floor_le (scale*r.base), Int.floor_le (scale*r.bonus)]

def Ordered (prev : Option Row) (rows : List Row) : Prop :=
  (prev.toList ++ rows).Pairwise separated

theorem Row.lo_lt_hi {r : Row} (h : r.Valid) : r.lo < r.hi := by
  have hpos : 0 < r.center := by
    unfold Label.center
    have hl : 0 < r.layer := h.1.1
    have hk : 0 < r.mode.slope := by cases r.mode <;> decide
    exact div_pos (by exact_mod_cast hl) (by exact_mod_cast hk)
  have hy := h.2.1
  cases hm : r.mode.positive
  · have eq : r.mode.sign = -1 := by simp [Mode.sign, hm]
    have hlt : f / r.center < (f-r.mode.sign*r.y)/r.center :=
      (div_lt_div_iff_of_pos_right hpos).2 (by rw [eq]; linarith)
    simp [Row.lo, Row.hi, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
  · have eq : r.mode.sign = 1 := by simp [Mode.sign, hm]
    have hlt : (f-r.mode.sign*r.y)/r.center < f/r.center :=
      (div_lt_div_iff_of_pos_right hpos).2 (by rw [eq]; linarith)
    simp [Row.lo, Row.hi, min_eq_right hlt.le, max_eq_left hlt.le, hlt]

theorem separated.le {a b : Row} (h : separated a b) : b.hi ≤ a.lo :=
  h.elim le_of_lt (fun h => le_of_eq h.1)

theorem separated.trans {a b c : Row} (hab : separated a b) (hbc : separated b c)
    (hb : b.Valid) : separated a c :=
  Or.inl (hbc.le.trans_lt (hb |> Row.lo_lt_hi |>.trans_le hab.le))

theorem scan_spec {prev : Option Row} {rows : List Row} {s : Totals}
    (h : scan prev rows = some s) :
    (∀ r ∈ rows, r.Valid) ∧ Ordered prev rows ∧
    rows.length = s.count ∧ (s.credit : ℚ) / scale ≤ exactMass rows := by
  induction rows generalizing prev s with
  | nil =>
    simp only [scan, Option.some.injEq] at h
    subst s
    constructor
    · simp
    constructor
    · cases prev <;> simp [Ordered]
    · simp [exactMass]
  | cons r rows ih =>
    by_cases ok : rowOK prev r = true
    · rw [scan, ite_eq_left ok] at h
      cases he : scan (some r) rows with
      | none => simp [he] at h
      | some t =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        subst s
        obtain ⟨hv, ho, hl, hm⟩ := ih he
        have hr : r.Valid := of_decide_eq_true ((Bool.and_eq_true_iff.mp ok).1)
        refine ⟨?_, ?_, by simp [hl], ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with eq | hq
          · simpa [eq] using hr
          · exact hv q hq
        · cases prev with
          | none => exact ho
          | some a =>
            have ha : separated a r := of_decide_eq_true ((Bool.and_eq_true_iff.mp ok).2)
            change (a::r::rows).Pairwise separated
            change (r::rows).Pairwise separated at ho
            refine List.pairwise_cons.mpr ⟨?_, ho⟩
            intro q hq
            rcases List.mem_cons.mp hq with eq | hq
            · simpa [eq] using ha
            · exact ha.trans ((List.pairwise_cons.mp ho).1 q hq) hr
        · simp only [Int.cast_add, add_div, exactMass, List.map_cons, List.sum_cons]
          unfold exactMass at hm
          linarith [r.credit_le]
    · simp [scan, ok] at h

def combine (left right : Totals) : Totals :=
  ⟨left.count+right.count,left.credit+right.credit⟩

theorem scan_append {prev : Option Row} {xs ys : List Row} {a b : Totals}
    (hx : scan prev xs = some a)
    (hy : scan (xs.getLast?.or prev) ys = some b) :
    scan prev (xs ++ ys) = some (combine a b) := by
  induction xs generalizing prev a with
  | nil =>
    simp only [scan, Option.some.injEq] at hx
    subst a
    simpa [combine] using hy
  | cons r xs ih =>
    by_cases ok : rowOK prev r = true
    · rw [scan, ite_eq_left ok] at hx
      cases he : scan (some r) xs with
      | none => simp [he] at hx
      | some t =>
        simp only [he, Option.map_some, Option.some.injEq] at hx
        subst a
        have hprev : (r::xs).getLast?.or prev = xs.getLast?.or (some r) := by
          cases xs with
          | nil => simp
          | cons q qs =>
            rw [List.getLast?_cons_cons]
            rw [List.getLast?_cons]
            rfl
        rw [hprev] at hy
        rw [List.cons_append, scan, ite_eq_left ok, ih he hy]
        simp [combine, add_assoc, add_comm]
    · simp [scan, ok] at hx

end FibonacciMass
