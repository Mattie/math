module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Lattice
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Integral elements of a nonarchimedean normed field

We use the given real-valued norm throughout, so no extra choice of a
valuation or a normalization of its value group is needed.
-/

namespace Expo.Ball

noncomputable section

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]

def integers : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  mul_mem' {x y} hx hy := by
    change ‖x * y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  neg_mem' {x} hx := by
    change ‖-x‖ ≤ 1
    rw [norm_neg]
    exact hx

theorem full : ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ a : integers K, (integers K).subtype a = x :=
  fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨a,rfl⟩; exact a.property⟩

variable {K}

theorem le_one (a : integers K) : ‖(a : K)‖ ≤ 1 := a.property

/-- A strict norm cut, allowed to be strictly smaller than the maximal ideal. -/
def cut (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    {c : ℝ} (hc : 0 < c) : Ideal (integers K) where
  carrier := {x | ‖(x : K)‖ < c}
  zero_mem' := by simpa
  add_mem' {x y} hx hy :=
    lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (x : K) (y : K)) (max_lt hx hy)
  smul_mem' a x hx := by
    change ‖(a : K) * (x : K)‖ < c
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (le_one a)) hx

theorem cut_mem {c : ℝ} (hc : 0 < c) (x : integers K) :
    x ∈ cut K hc ↔ ‖(x : K)‖ < c := Iff.rfl

theorem cut_proper {c : ℝ} (hc : 0 < c) (hle : c ≤ 1) : cut K hc ≠ ⊤ := by
  apply (cut K hc).ne_top_iff_one.mpr
  rw [cut_mem]
  simpa using not_lt_of_ge hle

/-- Divisibility by a nonzero element is comparison of norms. -/
theorem dvd_iff {a b : integers K} (ha : (a : K) ≠ 0) :
    a ∣ b ↔ ‖(b : K)‖ ≤ ‖(a : K)‖ := by
  constructor
  · rintro ⟨z, rfl⟩
    change ‖(a : K) * (z : K)‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (le_one z)
  · intro h
    refine ⟨⟨(b : K) / (a : K), ?_⟩, ?_⟩
    · change ‖(b : K) / (a : K)‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr ha)]
      exact h
    · apply Subtype.ext
      exact (mul_div_cancel₀ _ ha).symm

/-- Strict comparison gives a quotient in the maximal ideal. -/
theorem strict {a b : integers K} (h : ‖(b : K)‖ < ‖(a : K)‖) :
    ∃ z ∈ cut K zero_lt_one, b = a * z := by
  have ha : 0 < ‖(a : K)‖ := lt_of_le_of_lt (norm_nonneg _) h
  obtain ⟨z, rfl⟩ := (dvd_iff (norm_pos_iff.mp ha)).mpr h.le
  refine ⟨z, ?_, rfl⟩
  change ‖(a : K) * (z : K)‖ < _ at h
  rw [norm_mul] at h
  exact (mul_lt_iff_lt_one_right ha).mp h

theorem unit_iff (a : integers K) : IsUnit a ↔ ‖(a : K)‖ = 1 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have h' : (a : K) * (b : K) = 1 := congrArg (fun x : integers K => (x : K)) hb
    refine le_antisymm (le_one a) ?_
    calc
      1 = ‖(a : K) * (b : K)‖ := by rw [h', norm_one]
      _ ≤ _ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (le_one b)
  · intro h
    have hne : (a : K) ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
    exact isUnit_of_dvd_one ((dvd_iff hne).mpr (by simp [h]))

theorem plus_unit (z : integers K) (hz : z ∈ cut K zero_lt_one) : IsUnit (1 + z) := by
  rw [unit_iff]
  change ‖(1 : K) + (z : K)‖ = 1
  rw [cut_mem] at hz
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (show ‖(1 : K)‖ ≠ ‖(z : K)‖ by rw [norm_one]; exact hz.ne'), norm_one,
    max_eq_left hz.le]

theorem scale [IsAlgClosed K] {p : ℕ} (hp : p.Prime)
    {ρ : ℝ} (hr : 0 < ρ) (hr1 : ρ < 1) (hrad : ρ ^ (p - 1) = ‖(p : K)‖) :
    ∃ π : integers K, ‖(π : K)‖ = ρ ∧ π ^ (p - 1) = (p : integers K) := by
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : K) hpos
  have h : ‖a‖ = ρ := by
    apply (pow_left_inj₀ (norm_nonneg _) hr.le hpos.ne').mp
    rw [← norm_pow, ha, hrad]
  refine ⟨⟨a, show ‖a‖ ≤ 1 from h.le.trans hr1.le⟩, h, ?_⟩
  apply (integers K).subtype_injective
  rw [map_pow, map_natCast]
  exact ha

end
end Expo.Ball
