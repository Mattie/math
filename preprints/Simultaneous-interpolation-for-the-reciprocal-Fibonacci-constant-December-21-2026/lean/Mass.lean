module

public import MassData
public import MassGeometry
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace FibonacciMass
open FibonacciSpacing.Numeric

def rows : List Row := block 0 1536

theorem ordered_none {xs : List Row} (h : Ordered none xs) : xs.Pairwise separated := h

theorem verified_rows :
    (∀ r ∈ rows, r.Valid) ∧ rows.Pairwise separated ∧ rows.length = 8704 ∧
    mass ≤ exactMass rows := by
  have hc : mass ≤ (92430433679483580157489143807 : ℤ) / (scale : ℚ) := by
    norm_num [mass, scale]
  have hs : scan none rows = some ⟨8704,92430433679483580157489143807⟩ := checked_all.scan_ok
  obtain ⟨hv, ho, hl, hm⟩ := scan_spec hs
  exact ⟨hv, ordered_none ho, hl, hc.trans hm⟩

theorem rho_le : (rho:ℝ) ≤ 3/Real.pi^2 := by
  have hp : Real.pi^2 ≤ (9.86960440109 : ℝ) := calc
    _ ≤ (3.14159265358979323847 : ℝ)^2 :=
      pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le _
    _ ≤ _ := by norm_num
  rw [rho, Rat.cast_div, Rat.cast_ofNat]
  change (3:ℝ)/(9.86960440109:ℝ) ≤ 3/Real.pi^2
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos Real.pi_pos 2) hp

theorem Row.clearance {r : Row} (hr : r.Valid) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    r.widthAt q < (r.gap:ℝ)*r.loAt q := by
  have hpos : 0 < r.center := r.center_pos hr
  have hbase : r.y < r.gap*r.lo := by
    unfold Row.lo
    rw [min_div_div_right hpos.le, ← mul_div_assoc]
    exact hr.2.2.2.2.2.2
  have hb : (r.y:ℝ) < (r.gap:ℝ)*(r.lo:ℝ) := by exact_mod_cast hbase
  have hf : (0:ℝ) < (f:ℝ) := by norm_num [f,l]
  have hrpos := div_pos (sample_pos hq0 hq1) hf
  have hgap : (0:ℝ) ≤ (r.gap:ℝ) := by exact_mod_cast r.toLabel.gap_pos.le
  calc
    _ ≤ sample q/(f:ℝ)*(r.y:ℝ) := (r.widthAt_bounds hr hq0 hq1).2.2
    _ < sample q/(f:ℝ)*((r.gap:ℝ)*(r.lo:ℝ)) := mul_lt_mul_of_pos_left hb hrpos
    _ = (r.gap:ℝ)*(sample q/(f:ℝ)*(r.lo:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (r.interval_subset hr hq0 hq1).1 hgap

theorem Row.orderedAt {a b : Row} (ha : a.Valid) (hb : b.Valid)
    (hab : separated a b) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    b.hiAt q ≤ a.loAt q := by
  have hsep : (b.hi:ℝ) ≤ (a.lo:ℝ) := by exact_mod_cast hab.le
  have hf : (0:ℝ) < (f:ℝ) := by norm_num [f,l]
  have hp := (div_pos (sample_pos hq0 hq1) hf).le
  exact (b.interval_subset hb hq0 hq1).2.trans
    ((mul_le_mul_of_nonneg_left hsep hp).trans (a.interval_subset ha hq0 hq1).1)

end FibonacciMass
